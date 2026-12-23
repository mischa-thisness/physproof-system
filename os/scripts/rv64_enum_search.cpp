// Exhaustive search for short straight-line RV64IM programs.
//
//   g++ -O3 -march=native -std=c++17 -pthread -o rv64_enum_search rv64_enum_search.cpp
//   ./rv64_enum_search --list                 targets with their default instructions
//   ./rv64_enum_search p61_add 6              lengths 1 to 6, stop at the first length with a program
//   ./rv64_enum_search p61_add 6 --wrong      same search, one expected result is wrong: finds nothing
//   ./rv64_enum_search p61_mul 8 --part 1/4   length 8 only, the first quarter of the work
//   ./rv64_enum_search --self-test 200        plant random programs and find them again
//
// The lengths count ALU instructions. A leaf function also has a `ret`.
//
// WHAT IS SEARCHED. Programs in which every instruction is one of
//   add sub and or xor sltu slt mul mulhu   (register, register)
//   the immediate forms given by --imm      (e.g. `slli 3 61`: the shifts by 3 and by 61, no others)
// restricted to --ops, with at most --max-mul multiplications (default 2). An operand is `zero`, an input
// or any earlier result: the number of registers is not limited, so programs that need more than a0..a7
// are included. Other instructions (lui, the 32-bit forms, shifts by a register, mulh, div, rem, loads,
// stores, branches) and other immediates are not searched.
//
// WHAT "none" MEANS. For each length the search either prints programs or says `none`: no program of that
// length over these instructions gives the required result on all test vectors, so none computes the
// function. This is the output of a C++ program that has not been verified. It is evidence, not a theorem.
//
// WHAT A PRINTED PROGRAM MEANS. It is right on the test vectors and on 20000 more inputs, no more than that.
// Nothing here is trusted: the programs that the repository uses are proved correct in Lean.
//
// WHY THE PRUNING LOSES NOTHING. Lengths are searched in increasing order, from 0 (`zero` or an input). Take
// a program of the least length that is right on all test vectors.
//   1. Two of its values that agree on all test vectors could be merged, which would give a shorter one.
//      So a result that agrees with an earlier value is skipped.
//   2. An unused result could be deleted. So every result has to be used, and a prefix with more unused
//      results than the remaining instructions can consume is skipped.
//   3. Neighbours that do not depend on each other can be swapped. Swapping whenever the second has the
//      smaller `key` makes the sequence of keys lexicographically smaller, so it ends, in a program where
//      all independent neighbours are in order. Only those are visited.
//   4. The last instruction is not enumerated. If `last(x, y) = goal` on the first test vector, then x is
//      one of a few values or in one of a few intervals that depend on y and the goal (for `add` it is
//      `goal - y`). `Filter` collects them for all y; only an x that passes is tried with every last
//      instruction on all test vectors. Cases without such a description let every x pass.
// Test vectors are only added, never removed, so a length that was excluded stays excluded. A run with
// --part does not search the shorter lengths. Its `none` counts only if another run has excluded them
// without adding test vectors (it prints their number for each length).
//
// RESULTS, in ALU instructions, with the default instructions of each target:
//   ct_eq      2    nothing shorter
//   ct_select  4    nothing shorter; 5 with --max-mul 0
//   p61_add    6    nothing shorter
//   p61_mod    7    nothing shorter (a minute or two)
//   p61_mul    8    nothing shorter (--part 1/8 to 8/8 of length 7: ten minutes on 24 cores). Length 8 was
//                   only searched with fewer instructions, which takes less than a minute there:
//                   p61_mul 8 --ops "add sltu mul mulhu" --imm "slli 3 srli 3"
//   wc_mac     nothing up to 6. The program of the repository has 13; whether there is a shorter one is open.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;
using Rng = std::mt19937_64;

constexpr u64 P61 = (1ULL << 61) - 1;
constexpr int MAX_INPUTS = 3, MAX_LEN = 12, MAX_VALUES = 1 + MAX_INPUTS + MAX_LEN;
constexpr int FIRST_VECTORS = 16, MAX_VECTORS = 32, CHECK_VECTORS = 20000;

// ------------------------------------------------------------------ instructions

enum Op : uint8_t { ADD, SUB, AND, OR, XOR, SLTU, SLT, MUL, MULHU, SLLI, SRLI, SRAI, ADDI, XORI, ORI, ANDI, SLTIU, SLTI, NUM_OPS };
const char* const OP_NAMES[NUM_OPS] = {"add", "sub", "and", "or", "xor", "sltu", "slt", "mul", "mulhu",
                                       "slli", "srli", "srai", "addi", "xori", "ori", "andi", "sltiu", "slti"};

inline bool isImm(int op) { return op >= SLLI; }
inline bool isMul(int op) { return op == MUL || op == MULHU; }
inline u64 mulhu(u64 a, u64 b) { return (u64)(((u128)a * b) >> 64); }

// Operands are indices of values: 0 is `zero`, then the inputs, then the results. Immediate forms have b = a.
struct Ins {
    uint8_t op, a, b;
    int16_t imm;
    u64 key() const { return (u64)op << 32 | (u64)a << 24 | (u64)b << 16 | (uint16_t)imm; }
    bool uses(int value) const { return a == value || b == value; }
    uint32_t mask() const { return 1u << a | 1u << b; }
};

inline u64 eval(int op, u64 a, u64 b, int imm) {
    const u64 k = (u64)(i64)imm;
    switch (op) {
        case ADD: return a + b;
        case SUB: return a - b;
        case AND: return a & b;
        case OR: return a | b;
        case XOR: return a ^ b;
        case SLTU: return a < b;
        case SLT: return (i64)a < (i64)b;
        case MUL: return a * b;
        case MULHU: return mulhu(a, b);
        case SLLI: return a << imm;
        case SRLI: return a >> imm;
        case SRAI: return (u64)((i64)a >> imm);
        case ADDI: return a + k;
        case XORI: return a ^ k;
        case ORI: return a | k;
        case ANDI: return a & k;
        case SLTIU: return a < k;
        case SLTI: return (i64)a < (i64)k;
    }
    abort();
}

struct Imm { Op op; int k; };

struct InstructionSet {
    std::vector<Op> ops;
    std::vector<Imm> imms;
    int maxMul = 2;
};

// ------------------------------------------------------------------ problems

using Input = std::array<u64, MAX_INPUTS>;

struct Problem {
    int inputs = 0;
    std::vector<Input> tests, checks;  // `tests` prune the search, `checks` confirm a program
    std::vector<u64> testGoals, checkGoals;
};

struct Target {
    const char *name, *summary, *ops, *imms;
    int inputs;
    std::function<u64(const Input&)> spec;
    std::function<Input(Rng&, int)> sample;
};

u64 mulP(u64 a, u64 b) { return (u64)((u128)a * b % P61); }

u64 invP(u64 a) {  // a^(P61 - 2)
    u64 r = 1;
    for (u64 e = P61 - 2; e; e >>= 1, a = mulP(a, a)) if (e & 1) r = mulP(r, a);
    return r;
}

u64 field(Rng& r) {  // below 2^61 - 1, often at the edges
    switch (r() % 8) {
        case 0: return P61 - 1 - r() % 4;
        case 1: return r() % 4;
        case 2: return 1ULL << r() % 61;
        default: return r() % P61;
    }
}

u64 word(Rng& r) {
    switch (r() % 8) {
        case 0: return ~0ULL - r() % 16;
        case 1: return r() % 4;
        case 2: return 1ULL << r() % 64;
        case 3: return P61 * (1 + r() % 8) + r() % 5 - 2;
        default: return r();
    }
}

u64 edgeResult(Rng& r) { const u64 e[] = {0, 1, 2, P61 - 1, P61 - 2}; return e[r() % 5]; }

// Factors whose product is close to 0 modulo 2^61 - 1 in a third of the samples.
void factors(Rng& r, int i, u64& a, u64& b) {
    a = field(r), b = field(r);
    if (i % 3 == 0 && a) b = mulP(edgeResult(r), invP(a));
}

const char* const ALL_OPS = "add sub and or xor sltu slt mul mulhu";
const char* const NO_MUL = "add sub and or xor sltu slt";
const char* const P61_IMMS = "slli 2 3 4 61 srli 3 60 61 62 addi 1 -1 7 8 xori -1 andi 1 7 sltiu 1";
const char* const CT_IMMS = "srai 63 srli 63 addi 1 -1 xori 1 -1 andi 1 sltiu 1 slti 0 1";

const std::vector<Target>& targets() {
    auto mac = [](Rng& r, int i, u64& a, u64& b, u64& k) {
        factors(r, i, a, b), k = field(r);
        if (i % 2 == 0) k = (edgeResult(r) + P61 - mulP(a, b)) % P61;
    };
    static const std::vector<Target> all = {
        {"p61_mul", "a0 * a1 mod 2^61-1, both below 2^61-1", ALL_OPS, P61_IMMS, 2,
         [](const Input& x) { return mulP(x[0], x[1]); },
         [](Rng& r, int i) { Input x{}; factors(r, i, x[0], x[1]); return x; }},
        {"wc_mac", "a0 * a2 + a1 mod 2^61-1, all below 2^61-1", ALL_OPS, P61_IMMS, 3,
         [](const Input& x) { return (mulP(x[0], x[2]) + x[1]) % P61; },
         [mac](Rng& r, int i) { Input x{}; mac(r, i, x[0], x[2], x[1]); return x; }},
        {"wc_mac_tail", "the same from a0 = low and a1 = high word of 8 * k1 * msg, and a2 = k2", NO_MUL, P61_IMMS, 3,
         [](const Input& x) { return (u64)(((u128)(x[0] >> 3) + x[1] + x[2]) % P61); },
         [mac](Rng& r, int i) { u64 a, b, k; mac(r, i, a, b, k); const u128 q = (u128)(a << 3) * b; return Input{(u64)q, (u64)(q >> 64), k}; }},
        {"p61_mod", "a0 mod 2^61-1 for every 64-bit a0", ALL_OPS, P61_IMMS, 1,
         [](const Input& x) { return x[0] % P61; },
         [](Rng& r, int) { return Input{word(r)}; }},
        {"p61_add", "a0 + a1 mod 2^61-1, both below 2^61-1", ALL_OPS, P61_IMMS, 2,
         [](const Input& x) { return (x[0] + x[1]) % P61; },
         [](Rng& r, int i) { Input x{field(r), field(r)}; if (i % 2 == 0) x[1] = (edgeResult(r) + P61 - x[0]) % P61; return x; }},
        {"ct_select", "a0 != 0 ? a1 : a2", ALL_OPS, CT_IMMS, 3,
         [](const Input& x) { return x[0] ? x[1] : x[2]; },
         [](Rng& r, int i) { return Input{i % 2 ? 0 : word(r), word(r), word(r)}; }},
        {"ct_eq", "a0 == a1", ALL_OPS, CT_IMMS, 2,
         [](const Input& x) { return (u64)(x[0] == x[1]); },
         [](Rng& r, int i) { Input x{word(r), word(r)}; if (i % 2) x[1] = x[0]; return x; }},
    };
    return all;
}

Problem makeProblem(int inputs, const std::function<u64(const Input&)>& spec, const std::function<Input(Rng&, int)>& sample) {
    Problem p;
    p.inputs = inputs;
    Rng forTests(2), forChecks(3);
    for (int i = 0; i < FIRST_VECTORS; i++) p.tests.push_back(sample(forTests, i));
    for (int i = 0; i < CHECK_VECTORS; i++) p.checks.push_back(sample(forChecks, i));
    // The filter uses the first vector only. It is sharp if the result there is odd, not a square, and all words look random.
    for (int i = 0; i < 10000; i++) {
        const Input x = sample(forTests, i);
        const auto random = [](u64 w) { const int ones = __builtin_popcountll(w); return ones > 22 && ones < 42; };
        if (spec(x) % 2 && spec(x) % 8 != 1 && random(spec(x)) && std::all_of(x.begin(), x.begin() + inputs, random)) { p.tests.insert(p.tests.begin(), x); break; }
    }
    for (const Input& x : p.tests) p.testGoals.push_back(spec(x));
    for (const Input& x : p.checks) p.checkGoals.push_back(spec(x));
    return p;
}

// ------------------------------------------------------------------ search

using Program = std::vector<Ins>;

u64 run(const Program& program, int inputs, const Input& x) {
    u64 v[MAX_VALUES] = {0};
    int n = 1;
    for (int i = 0; i < inputs; i++) v[n++] = x[i];
    for (const Ins& c : program) v[n] = eval(c.op, v[c.a], v[c.b], c.imm), n++;
    return v[n - 1];
}

struct Outcome {
    int length = 0;                 // of the programs found, 0 if there are none
    u64 count = 0;                  // of programs of that length
    std::vector<Program> programs;  // the first ones
    bool trivial = false;           // the result is always `zero` or an input
    bool inconclusive = false;      // test vectors could not be made strong enough
};

class Search {
public:
    Search(Problem problem, const InstructionSet& set, int threads, size_t keep, bool quiet)
        : problem(std::move(problem)), set(set), threads(threads), keep(keep), quiet(quiet) {}

    // Lengths 1 to `maxLength`. With parts > 1 only `maxLength`, and of that only the given part of the work.
    Outcome upTo(int maxLength, int part = 0, int parts = 1) {
        for (int n = 1 + problem.inputs; n <= problem.inputs + maxLength; n++) buildTables(n);
        // Length 0. Rule 1 needs test vectors on which the goal differs from `zero` and from each input.
        for (int i = 0; i <= problem.inputs; i++) {
            const auto differs = [&](const std::vector<Input>& xs, const std::vector<u64>& goals) {
                size_t j = 0;
                while (j < xs.size() && goals[j] == (i ? xs[j][i - 1] : 0)) j++;
                return j;
            };
            if (differs(problem.tests, problem.testGoals) < problem.tests.size()) continue;
            const size_t j = differs(problem.checks, problem.checkGoals);
            if (j == problem.checks.size()) return {0, 0, {}, true, false};
            problem.tests.push_back(problem.checks[j]);
            problem.testGoals.push_back(problem.checkGoals[j]);
        }
        for (int length = parts > 1 ? maxLength : 1; length <= maxLength; length++) {
            for (;;) {
                const auto t0 = std::chrono::steady_clock::now();
                visited = 0, found = 0, wrong = 0;
                counterexamples.clear(), programs.clear();
                searchLength(length, part, parts);
                const double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (!quiet) {
                    printf("length %d: %s", length, found ? "" : "none");
                    if (found) printf("%llu programs", (unsigned long long)found);
                    printf(" (%.3g values, %.1f s, %zu test vectors", (double)visited, seconds, problem.tests.size());
                    if (wrong) printf(", %llu programs right on these but not in general", (unsigned long long)wrong);
                    puts(")"), fflush(stdout);
                }
                if (found) return {length, found, programs, false, false};
                if (!wrong) break;
                for (size_t i : counterexamples) {
                    if ((int)problem.tests.size() == MAX_VECTORS) return {0, 0, {}, false, true};
                    problem.tests.push_back(problem.checks[i]);
                    problem.testGoals.push_back(problem.checkGoals[i]);
                }
            }
        }
        return {};
    }

private:
    struct Run { Op op; int begin, end; };
    struct List {  // instructions in order of `key`, and the stretches with the same operation
        std::vector<Ins> ins;
        std::vector<Run> runs;
    };
    struct Table { List newest, older; };  // the instructions that read the last value, and the others

    // What a value y contributes to `Filter`: x such that some `last(x, y)` is the goal.
    struct Partner {
        u64 exact[4], mask[2], bits[2];   // x = exact, or x & mask = bits
        u64 quotient, lo, width;          // for `mul` x = quotient, for `mulhu` lo <= x <= lo + width
        int exacts = 0, masks = 0;
        bool all = false, hasQuotient = false, hasRange = false, allByMul = false;
    };
    struct Prefix {
        int n = 0, muls = 0;  // number of values, of multiplications
        uint32_t used = 0;    // values that need not be used any more
        Program program;
        u64 v[MAX_VALUES][MAX_VECTORS];
        Partner partner[MAX_VALUES];
        uint32_t unused() const { return ~used & ((1u << n) - 1); }
    };

    Problem problem;
    const InstructionSet set;
    const int threads;
    const size_t keep;
    const bool quiet;
    // tables[n][unused >> (1 + inputs)]: the instructions for n values that leave at most one of `unused`.
    std::vector<Table> tables[MAX_VALUES];
    std::atomic<u64> visited{0}, found{0}, wrong{0};
    std::mutex mutex;
    std::vector<size_t> counterexamples;
    std::vector<Program> programs;

    void buildTables(int n) {
        std::vector<Ins> all;
        const auto put = [&](int op, int a, int b, int imm) { all.push_back({(uint8_t)op, (uint8_t)a, (uint8_t)b, (int16_t)imm}); };
        for (const Op op : set.ops)
            for (int a = 0; a < n; a++)
                for (int b = 0; b < n; b++) {
                    // Left out: the second order of a commutative operation, and results that equal
                    // `zero` or an operand for every input.
                    if (op == SUB || op == SLTU) { if (a != b && b) put(op, a, b, 0); }
                    else if (op == SLT) { if (a != b) put(op, a, b, 0); }
                    else if (a && a <= b && (a != b || op == ADD || isMul(op))) put(op, a, b, 0);
                }
        for (const Imm& i : set.imms)
            for (int a = 0; a < n; a++) put(i.op, a, a, i.k);
        std::sort(all.begin(), all.end(), [](const Ins& x, const Ins& y) { return x.key() < y.key(); });
        const int shift = 1 + problem.inputs;
        tables[n].resize(1u << (n - shift));
        for (uint32_t i = 0; i < tables[n].size(); i++)
            if (__builtin_popcount(i) <= 3)
                for (const Ins& c : all) {
                    if (__builtin_popcount(i << shift & ~c.mask()) > 1) continue;
                    List& t = c.uses(n - 1) ? tables[n][i].newest : tables[n][i].older;
                    if (t.runs.empty() || t.runs.back().op != c.op) t.runs.push_back({(Op)c.op, (int)t.ins.size(), 0});
                    t.ins.push_back(c);
                    t.runs.back().end = (int)t.ins.size();
                }
    }

    const Table& everything(int n) const { return tables[n][0]; }

    // First instruction of a list of `older` that may follow the last instruction of the prefix (rule 3).
    static int firstOlder(const Prefix& s, const List& older) {
        if (s.program.empty()) return 0;
        const u64 key = s.program.back().key();
        return (int)(std::lower_bound(older.ins.begin(), older.ins.end(), key, [](const Ins& c, u64 k) { return c.key() < k; }) - older.ins.begin());
    }

    void searchLength(int length, int part, int parts) {
        unaryFilter = makeUnaryFilter();
        Prefix start;
        start.n = 1 + problem.inputs;
        start.used = (1u << start.n) - 1;  // inputs may stay unused
        memset(start.v, 0, sizeof start.v);
        for (size_t t = 0; t < problem.tests.size(); t++)
            for (int i = 0; i < problem.inputs; i++) start.v[1 + i][t] = problem.tests[t][i];
        for (int i = 0; i < start.n; i++) start.partner[i] = partnerOf(start.v[i][0]);
        if (length == 1) {
            if (part) return;
            for (const List* t : {&everything(start.n).newest, &everything(start.n).older})
                for (const Ins& c : t->ins) if (!isMul(c.op) || set.maxMul) check({c});
            return;
        }
        // Split at two instructions before the scan of the last two, or earlier.
        std::vector<Prefix> jobs;
        const int split = std::min(2, length - 2);
        int number = 0;
        extend(start, length, length - split, [&](const Prefix& s) { if (number++ % parts == part) jobs.push_back(s); });
        std::atomic<size_t> next{0};
        std::vector<std::thread> pool;
        for (int i = 0; i < threads; i++)
            pool.emplace_back([&] {
                for (size_t j; (j = next++) < jobs.size();) {
                    u64 count = 0;
                    extend(jobs[j], length - split, 2, [&](const Prefix& s) { count += scan(s); });
                    visited += count;
                }
            });
        for (std::thread& t : pool) t.join();
    }

    // Calls `visit` for every continuation of `s` that has `stop` of its `left` instructions left.
    template <class Visit> void extend(Prefix& s, int left, int stop, const Visit& visit) {
        if (left == stop) return visit(s);
        const auto step = [&](const Ins& c) {
            if (isMul(c.op) && s.muls == set.maxMul) return;
            const int n = s.n;
            const uint32_t used = s.used | c.mask();
            const size_t vectors = problem.tests.size();
            // Rule 2: an instruction reduces the number of unused results by at most one, and one has to remain.
            if (__builtin_popcount(~used & ((1u << n) - 1)) + 1 > left) return;
            // Rule 1.
            u64* const r = s.v[n];
            evalAll(c, s.v[c.a], s.v[c.b], r, vectors);
            for (int i = 0; i < n; i++)
                if (r[0] == s.v[i][0] && !memcmp(r, s.v[i], vectors * sizeof(u64))) return;
            const uint32_t before = s.used;
            s.n++, s.muls += isMul(c.op), s.used = used, s.program.push_back(c);
            s.partner[n] = partnerOf(r[0]);
            extend(s, left - 1, stop, visit);
            s.n--, s.muls -= isMul(c.op), s.used = before, s.program.pop_back();
        };
        // `step` returns to the state before it, but the tables are chosen for that state.
        const Table& t = everything(s.n);
        const size_t first = firstOlder(s, t.older);
        for (const Ins& c : t.newest.ins) step(c);
        for (size_t i = first; i < t.older.ins.size(); i++) step(t.older.ins[i]);
    }

    // `eval` with a constant operation, which the compiler can turn into a vector loop.
    template <class Body> static void withOp(int op, const Body& body) {
        switch (op) {
#define CASE(OP) case OP: body([](u64 a, u64 b, int imm) { return eval(OP, a, b, imm); }); return;
            CASE(ADD) CASE(SUB) CASE(AND) CASE(OR) CASE(XOR) CASE(SLTU) CASE(SLT) CASE(MUL) CASE(MULHU)
            CASE(SLLI) CASE(SRLI) CASE(SRAI) CASE(ADDI) CASE(XORI) CASE(ORI) CASE(ANDI) CASE(SLTIU) CASE(SLTI)
#undef CASE
        }
        abort();
    }

    static void evalAll(const Ins& c, const u64* a, const u64* b, u64* r, size_t vectors) {
        withOp(c.op, [&](auto op) { for (size_t t = 0; t < vectors; t++) r[t] = op(a[t], b[t], c.imm); });
    }

    // Values x of the last but one instruction that some last instruction can turn into the goal, on the
    // first test vector (rule 4). May let too many pass, never too few.
    struct Filter {
        static constexpr int BITS = 12, BLOCK = 6, MORE = 12;
        // Hashed sets of single values, and of blocks of 2^BLOCK values that contain a short range.
        u64 exact[(1 << BITS) / 64] = {0}, blocks[(1 << BITS) / 64] = {0};
        struct { u64 lo, width; } range[MORE];   // lo <= x <= lo + width
        struct { u64 mask, bits; } fixed[MORE];  // x & mask = bits
        u64 goal;
        int ranges = 0, fixeds = 0;
        bool all = false, square = false;

        static u64 slot(u64 x) { return x * 0x9E3779B97F4A7C15ULL >> (64 - BITS); }
        void add(u64 x) { const u64 i = slot(x); exact[i / 64] |= 1ULL << i % 64; }
        void addBlock(u64 x) { const u64 i = slot(x >> BLOCK); blocks[i / 64] |= 1ULL << i % 64; }
        void addRange(u64 lo, u64 width) {
            if (width < 1 << BLOCK) addBlock(lo), addBlock(lo + width);
            else if (ranges < MORE) range[ranges++] = {lo, width};
            else all = true;
        }
        void addFixed(u64 mask, u64 bits) {
            if (fixeds < MORE) fixed[fixeds++] = {mask, bits}; else all = true;
        }
        void add(const Partner& p, bool noMul) {
            for (int i = 0; i < p.exacts; i++) add(p.exact[i]);
            for (int i = 0; i < p.masks; i++) addFixed(p.mask[i], p.bits[i]);
            all |= p.all;
            if (noMul) return;
            if (p.hasQuotient) add(p.quotient);
            if (p.hasRange) addRange(p.lo, p.width);
            all |= p.allByMul;
        }

        bool pass(u64 x) const {
            const u64 i = slot(x), j = slot(x >> BLOCK);
            bool ok = all | (exact[i / 64] >> i % 64 & 1) | (blocks[j / 64] >> j % 64 & 1);
            for (int k = 0; k < ranges; k++) ok |= x - range[k].lo <= range[k].width;
            for (int k = 0; k < fixeds; k++) ok |= (x & fixed[k].mask) == fixed[k].bits;
            if (square) ok |= x * x == goal;
            return ok;
        }
    };
    Filter unaryFilter;

    Partner partnerOf(u64 y) const {
        Partner p;
        const u64 g = problem.testGoals[0];
        for (const Op op : set.ops)
            switch (op) {
                case ADD: p.exact[p.exacts++] = g - y; break;
                case SUB: p.exact[p.exacts++] = g + y, p.exact[p.exacts++] = y - g; break;
                case XOR: p.exact[p.exacts++] = g ^ y; break;
                case AND: if ((y & g) == g) p.mask[p.masks] = y, p.bits[p.masks++] = g; break;
                case OR: if ((y | g) == g) p.mask[p.masks] = ~y, p.bits[p.masks++] = g & ~y; break;
                case MUL:
                    if (y & 1) {  // x = g / y modulo 2^64
                        u64 inverse = y;
                        for (int i = 0; i < 5; i++) inverse *= 2 - y * inverse;
                        p.hasQuotient = true, p.quotient = g * inverse;
                    } else if (!g || (y && __builtin_ctzll(y) <= __builtin_ctzll(g))) p.allByMul = true;
                    break;
                case MULHU:  // g * 2^64 <= x * y < (g + 1) * 2^64
                    if (y > g) {
                        p.hasRange = true, p.lo = (u64)((((u128)g << 64) + (y - 1)) / y);
                        p.width = (u64)((((u128)g << 64) + ~0ULL) / y) - p.lo;
                    } else if (!y && !g) p.allByMul = true;
                    break;
                default: p.all |= g <= 1; break;  // sltu, slt
            }
        return p;
    }

    // The part of the filter that does not depend on the values: `last` reads x only.
    Filter makeUnaryFilter() const {
        Filter f;
        const u64 g = f.goal = problem.testGoals[0];
        for (const Op op : set.ops) {
            if (op == ADD && g % 2 == 0) f.add(g / 2), f.add(g / 2 + (1ULL << 63));  // x + x
            f.square |= op == MUL && (g % 2 == 0 || g % 8 == 1);  // x * x: odd squares are 1 modulo 8
            if (op == MULHU) {                                    // g * 2^64 <= x * x < (g + 1) * 2^64
                const auto root = [](u128 square) {  // rounded down
                    u64 r = 0;
                    for (u64 bit = 1ULL << 63; bit; bit >>= 1) if ((u128)(r | bit) * (r | bit) <= square) r |= bit;
                    return r;
                };
                const u64 lo = g ? root(((u128)g << 64) - 1) + 1 : 0;
                f.addRange(lo, root(((u128)g << 64) + ~0ULL) - lo);
            }
        }
        for (const Imm& i : set.imms) {
            const u64 k = (u64)(i64)i.k;
            switch (i.op) {
                case ADDI: f.add(g - k); break;
                case XORI: f.add(g ^ k); break;
                case SRLI: if (g << i.k >> i.k == g) f.addRange(g << i.k, (1ULL << i.k) - 1); break;
                case SRAI: if ((u64)((i64)(g << i.k) >> i.k) == g) f.addRange(g << i.k, (1ULL << i.k) - 1); break;
                case SLLI: f.all |= g >> i.k << i.k == g; break;
                case ANDI: f.all |= (g & k) == g; break;
                case ORI: f.all |= (g | k) == g; break;
                default: f.all |= g <= 1; break;
            }
        }
        return f;
    }

    // Tries all pairs of last instructions. Returns the number of values that the first of them took.
    u64 scan(const Prefix& s) {
        const bool noMul = s.muls == set.maxMul;
        Filter filter = unaryFilter;
        filter.square &= !noMul;
        for (int i = 0; i < s.n; i++) filter.add(s.partner[i], noMul);
        u64 v[MAX_VALUES], count = 0;
        for (int i = 0; i < s.n; i++) v[i] = s.v[i][0];
        const auto scanList = [&](const List& t, int first) {
            for (const Run& r : t.runs) {
                if (r.end <= first || (isMul(r.op) && noMul)) continue;
                const Ins *begin = t.ins.data() + std::max(r.begin, first), *end = t.ins.data() + r.end;
                count += end - begin;
                withOp(r.op, [&](auto op) {
                    for (const Ins* c = begin; c < end; c++)
                        if (__builtin_expect(filter.pass(op(v[c->a], v[c->b], c->imm)), 0)) tryPair(s, *c, v);
                });
            }
        };
        const Table& t = tables[s.n][s.unused() >> (1 + problem.inputs)];
        scanList(t.newest, 0);
        scanList(t.older, firstOlder(s, t.older));
        return count;
    }

    // Tries every last instruction that reads the result of `c` and all other unused results.
    void tryPair(const Prefix& s, const Ins& c, const u64* v) {
        u64 w[MAX_VALUES];
        std::copy(v, v + s.n, w);
        w[s.n] = eval(c.op, v[c.a], v[c.b], c.imm);
        const uint32_t unused = s.unused() & ~c.mask();
        const bool noMul = s.muls + isMul(c.op) >= set.maxMul;
        for (const Ins& last : everything(s.n + 1).newest.ins)
            if (eval(last.op, w[last.a], w[last.b], last.imm) == problem.testGoals[0] && !(unused & ~last.mask()) && !(isMul(last.op) && noMul)) {
                Program program = s.program;
                program.push_back(c), program.push_back(last);
                check(program);
            }
    }

    // Runs a program on all test vectors.
    void check(const Program& program) {
        for (size_t i = 0; i < problem.tests.size(); i++)
            if (run(program, problem.inputs, problem.tests[i]) != problem.testGoals[i]) return;
        report(program);
    }

    void report(const Program& program) {
        for (size_t i = 0; i < problem.checks.size(); i++)
            if (run(program, problem.inputs, problem.checks[i]) != problem.checkGoals[i]) {
                std::lock_guard<std::mutex> lock(mutex);
                if (wrong++ < 4) counterexamples.push_back(i);
                return;
            }
        std::lock_guard<std::mutex> lock(mutex);
        if (found++ < keep) programs.push_back(program);
    }
};

// ------------------------------------------------------------------ output

uint32_t encode(const Ins& c, int rd, int rs1, int rs2) {
    const auto r = [&](uint32_t f7, uint32_t f3) { return f7 << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | 0x33; };
    const auto i = [&](uint32_t imm, uint32_t f3) { return (imm & 0xFFF) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | 0x13; };
    switch (c.op) {
        case ADD: return r(0, 0);
        case SUB: return r(0x20, 0);
        case AND: return r(0, 7);
        case OR: return r(0, 6);
        case XOR: return r(0, 4);
        case SLTU: return r(0, 3);
        case SLT: return r(0, 2);
        case MUL: return r(1, 0);
        case MULHU: return r(1, 3);
        case SLLI: return i(c.imm, 1);
        case SRLI: return i(c.imm, 5);
        case SRAI: return i(0x400 | c.imm, 5);
        case ADDI: return i(c.imm, 0);
        case XORI: return i(c.imm, 4);
        case ORI: return i(c.imm, 6);
        case ANDI: return i(c.imm, 7);
        case SLTIU: return i(c.imm, 3);
        case SLTI: return i(c.imm, 2);
    }
    abort();
}

// Registers a0..a7: a result takes the first one whose value is not needed any more, the last one a0.
bool print(const Program& program, int inputs) {
    int reg[MAX_VALUES] = {0}, lastUse[MAX_VALUES] = {0};
    bool busy[8] = {false};
    for (int i = 0; i < inputs; i++) reg[1 + i] = 10 + i;
    for (size_t i = 0; i < program.size(); i++) lastUse[program[i].a] = lastUse[program[i].b] = (int)i + 1;
    for (int i = 0; i < inputs; i++) busy[i] = lastUse[1 + i] > 0;
    std::string text, words;
    for (size_t i = 0; i < program.size(); i++) {
        const Ins& c = program[i];
        for (const int o : {c.a, c.b}) if (o && lastUse[o] == (int)i + 1) busy[reg[o] - 10] = false;
        const int free = (int)(std::find(busy, busy + 8, false) - busy);
        if (free == 8) return puts("  (needs more than a0..a7)"), false;
        reg[1 + inputs + i] = 10 + free, busy[free] = true;
        const auto name = [&](int value) { return value ? "a" + std::to_string(reg[value] - 10) : std::string("zero"); };
        text += std::string(i ? "; " : "  ") + OP_NAMES[c.op] + " a" + std::to_string(free) + "," + name(c.a) + "," + (isImm(c.op) ? std::to_string(c.imm) : name(c.b));
        char hex[16];
        snprintf(hex, sizeof hex, "%08x ", encode(c, 10 + free, reg[c.a], reg[c.b]));
        words += hex;
    }
    printf("%s; ret\n  words: %s00008067\n", text.c_str(), words.c_str());
    return true;
}

// ------------------------------------------------------------------ command line

[[noreturn]] void fail(const std::string& message) { fprintf(stderr, "error: %s\n", message.c_str()); exit(2); }

InstructionSet parseSet(const std::string& ops, const std::string& imms, int maxMul) {
    InstructionSet set;
    set.maxMul = maxMul;
    Op current = NUM_OPS;
    std::string token;
    const auto take = [&](bool immediates) {
        if (token.empty()) return;
        const int op = (int)(std::find(OP_NAMES, OP_NAMES + NUM_OPS, token) - OP_NAMES);
        if (op < NUM_OPS) {
            if (isImm(op) != immediates) fail("`" + token + "` belongs to the other list");
            if (!immediates && std::count(set.ops.begin(), set.ops.end(), op)) fail("`" + token + "` is listed twice");
            if (immediates) current = (Op)op; else set.ops.push_back((Op)op);
        } else {
            char* end;
            const long k = strtol(token.c_str(), &end, 10);
            if (*end || !immediates || current == NUM_OPS) fail("cannot read `" + token + "`");
            const bool shift = current == SLLI || current == SRLI || current == SRAI;
            if (shift ? k < 1 || k > 63 : k < -2048 || k > 2047) fail("immediate out of range: " + token);
            set.imms.push_back({current, (int)k});
        }
        token.clear();
    };
    for (const bool immediates : {false, true}) {
        for (const char ch : (immediates ? imms : ops) + " ") if (ch == ' ') take(immediates); else token += ch;
    }
    return set;
}

// A random program over `set` that uses all its results.
Program randomProgram(Rng& r, const InstructionSet& set, int inputs, int length) {
    for (;;) {
        Program program;
        uint32_t unused = 0;
        int muls = 0;
        const bool wide = r() % 2;  // first results that do not depend on each other, then combine them
        const auto operand = [&]() -> uint8_t {
            const int n = 1 + inputs + (int)program.size();
            if (wide && (int)program.size() < (length + 1) / 2) return (uint8_t)(1 + r() % inputs);
            if (unused && (wide || r() % 3)) for (;;) { const int i = (int)(r() % n); if (unused >> i & 1) return (uint8_t)i; }
            return (uint8_t)(r() % n);
        };
        while ((int)program.size() < length) {
            const size_t pick = r() % (set.ops.size() + set.imms.size());
            Ins c;
            if (pick < set.ops.size()) {
                c = {set.ops[pick], operand(), operand(), 0};
                if (r() % 6 == 0) c.b = c.a;
                if (isMul(c.op) && ++muls > set.maxMul) break;
            } else {
                c.op = set.imms[pick - set.ops.size()].op, c.a = c.b = operand(), c.imm = (int16_t)set.imms[pick - set.ops.size()].k;
            }
            unused = (unused & ~c.mask()) | 1u << (1 + inputs + program.size());
            program.push_back(c);
        }
        if ((int)program.size() == length && __builtin_popcount(unused) == 1) return program;
    }
}

// Takes random programs as the specification. The search has to find a program of that length or a shorter one.
int selfTest(int rounds, int threads, u64 seed) {
    // Random programs hardly reach this: the goal and one factor of the last `mulhu` are 0 on the first test vector.
    const auto product = [](const Input& x) { return mulhu(~x[0], x[1] >> 60); };
    const auto smallFirst = [](Rng& q, int i) { return Input{q(), i % 2 ? q() : q() >> 8, 0}; };
    if (Search(makeProblem(2, product, smallFirst), parseSet("mulhu", "srli 60 xori -1", 2), threads, 1, true).upTo(3).length != 3)
        return puts("self-test FAILED: mulhu by a value that is 0 on the first test vector"), 1;
    Rng r(seed);
    int inconclusive = 0;
    for (int round = 0; round < rounds;) {
        const int inputs = 1 + (int)(r() % 3), length = 1 + (int)(r() % 5);
        InstructionSet set;
        for (int op = ADD; op <= MULHU; op++) if (r() % 3 == 0) set.ops.push_back((Op)op);
        while (set.imms.size() < r() % 4 || set.ops.size() + set.imms.size() < 4) {
            const Op op = (Op)(SLLI + r() % (NUM_OPS - SLLI));
            set.imms.push_back({op, op <= SRAI ? 1 + (int)(r() % 63) : (int)(r() % 4096) - 2048});
        }
        const Program planted = randomProgram(r, set, inputs, length);
        const auto spec = [&](const Input& x) { return run(planted, inputs, x); };
        const auto sample = [](Rng& q, int) { return Input{word(q), word(q), word(q)}; };
        const Outcome o = Search(makeProblem(inputs, spec, sample), set, threads, 1, true).upTo(length);
        if (o.trivial) continue;
        inconclusive += o.inconclusive;
        if (!o.length && !o.inconclusive) {
            printf("self-test FAILED in round %d: planted program of length %d not found\n", round, length);
            print(planted, inputs);
            return 1;
        }
        round++;
    }
    printf("self-test: %d planted programs, all found, %d inconclusive\n", rounds, inconclusive);
    return 0;
}

int main(int argc, char** argv) {
    std::vector<std::string> plain;
    std::string ops, imms;
    bool hasOps = false, hasImms = false, wrong = false;
    int threads = std::max(1u, std::thread::hardware_concurrency()), maxMul = 2, show = 5, rounds = 0, part = 1, parts = 1;
    for (int i = 1; i < argc; i++) {
        const std::string a = argv[i];
        const auto value = [&]() -> std::string { if (++i == argc) fail(a + " needs a value"); return argv[i]; };
        if (a == "--ops") ops = value(), hasOps = true;
        else if (a == "--imm") imms = value(), hasImms = true;
        else if (a == "--max-mul") maxMul = atoi(value().c_str());
        else if (a == "--threads") threads = std::max(1, atoi(value().c_str()));
        else if (a == "--show") show = atoi(value().c_str());
        else if (a == "--part") { if (sscanf(value().c_str(), "%d/%d", &part, &parts) != 2 || part < 1 || part > parts) fail("--part needs I/N with 1 <= I <= N"); }
        else if (a == "--wrong") wrong = true;
        else if (a == "--self-test") rounds = std::max(1, atoi(value().c_str()));
        else if (a == "--list") {
            for (const Target& t : targets()) printf("%-12s %s\n  --ops \"%s\"\n  --imm \"%s\"\n", t.name, t.summary, t.ops, t.imms);
            return 0;
        } else if (a.rfind("--", 0) == 0) fail("unknown option " + a);
        else plain.push_back(a);
    }
    if (rounds) return selfTest(rounds, threads, 1);
    if (plain.size() != 2) fail("usage: rv64_enum_search TARGET MAX_LENGTH [--ops LIST] [--imm LIST] [--max-mul N] [--threads N] [--show N] [--part I/N] [--wrong] | --list | --self-test N");
    const auto t = std::find_if(targets().begin(), targets().end(), [&](const Target& x) { return plain[0] == x.name; });
    if (t == targets().end()) fail("unknown target " + plain[0]);
    const int maxLength = atoi(plain[1].c_str());
    if (maxLength < 1 || maxLength > MAX_LEN) fail("the length must be 1 to " + std::to_string(MAX_LEN));

    Problem problem = makeProblem(t->inputs, t->spec, t->sample);
    if (wrong) problem.testGoals.back()++;
    const std::string useOps = hasOps ? ops : t->ops, useImms = hasImms ? imms : t->imms;
    printf("%s: %s\n  ops: %s\n  immediates: %s\n  at most %d multiplications%s\n", t->name, t->summary, useOps.c_str(), useImms.c_str(), maxMul,
           wrong ? "\n  CONTROL: one expected result is wrong" : "");
    if (parts > 1) printf("  part %d of %d of length %d; shorter lengths are not searched (see `--part` in the source)\n", part, parts, maxLength);
    const Outcome o = Search(problem, parseSet(useOps, useImms, maxMul), threads, (size_t)show, false).upTo(maxLength, part - 1, parts);
    for (const Program& p : o.programs) print(p, t->inputs);
    if (o.trivial) puts("no instruction is needed: the result is always zero or an input");
    if (o.inconclusive) puts("inconclusive: too many programs are right on the test vectors only");
    return o.length ? 0 : 1;
}
