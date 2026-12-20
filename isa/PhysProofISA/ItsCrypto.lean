/-!
# PhysProofISA.ItsCrypto — Information-Theoretic Cryptography (Zero Computational Assumptions)

Mechanically verifies **P=NP- and P=BQP-invariant** cryptographic primitives in pure Lean 4 core
with **0 `sorry`**, **0 custom axioms**, **0 `ofReduceBool`**, and **0 computational hardness
assumptions** (no factoring, no discrete log, no LWE, no random oracle):

1. **One-Time Pad (Vernam Cipher — Shannon Perfect Secrecy):**
   - `otp_involutive`: exact decryption correctness (`otpDecrypt (otpEncrypt msg key) key = msg`).
   - `otp_bijective`: for every plaintext `msg : BitVec n`, key encryption `otpEncrypt msg` is a
     bijection `BitVec n → BitVec n` (injective + surjective).
   - `otp_unique_key`: for every plaintext `msg` and ciphertext `ct`, there exists a UNIQUE key `k`
     with `otpEncrypt msg k = ct` (implying zero mutual information $I(M; C) = 0$ under uniform key).
   - `otpXorList_involutive` & `otpXorList_unique_key`: byte-slice variants matching
     `firmware/src/lib.rs` (`otp_xor_slice_zeroize`).

2. **Machine-Checked Primality of the Stage-1 Mersenne Prime `P61 = 2^61 - 1`:**
   - Complete self-contained elementary proof of Fermat's Little Theorem (`fermat_little_theorem`)
     and Pocklington's Primality Criterion (`pocklington_prime_4`), discharging `p61_prime : IsPrime P61`
     via primitive root `g = 37` and factored divisor `F = 61 * 151 * 331 * 1321` (`F^2 > P61`).

3. **Wegman–Carter Strongly Universal₂ MAC over $\mathbb{F}_p$ and $\mathbb{F}_{2^{61}-1}$:**
   - `wcMac_single_uniform`: exact uniformity of single-message authentication tags.
   - `wcMac_universal_unique_key`: for ANY prime `p`, ANY two distinct messages `m1 ≠ m2`, and ANY
     target tags `t1, t2`, there exists a **UNIQUE** key pair `(k1, k2) : Fin p × Fin p` mapping
     `m1 ↦ t1` and `m2 ↦ t2` — establishing the unconditional information-theoretic forgery bound
     $1/p$ even against an unbounded `P = NP` or `P = BQP` adversary.
   - `wcMac61_universal_unique_key`: concrete instantiation at Mersenne prime `P61 = 2^61 - 1`
     (forgery probability exactly $1 / (2^{61} - 1) < 4.4 \times 10^{-19}$), matching `wc_mac_block`
     and `wc_mac_poly` in `firmware/src/lib.rs`.
-/

namespace PhysProofISA.ItsCrypto

/-- Self-contained bijectivity predicate using Lean core `Function.Injective` and `Function.Surjective`. -/
def Bijective {α β : Sort _} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-! ### Part 1: One-Time Pad (Vernam Cipher — Shannon Perfect Secrecy Foundation) -/

/-- One-Time Pad encryption over `n`-bit vectors (`BitVec n`). -/
def otpEncrypt {n : Nat} (msg key : BitVec n) : BitVec n :=
  msg ^^^ key

/-- One-Time Pad decryption over `n`-bit vectors (`BitVec n`). -/
def otpDecrypt {n : Nat} (ct key : BitVec n) : BitVec n :=
  ct ^^^ key

/-- Exact involutivity of One-Time Pad encryption/decryption. -/
theorem otp_involutive {n : Nat} (msg key : BitVec n) :
    otpDecrypt (otpEncrypt msg key) key = msg := by
  unfold otpEncrypt otpDecrypt
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Shannon Perfect Secrecy bijection: for ANY fixed plaintext `msg : BitVec n`,
    the key-to-ciphertext map `fun key => otpEncrypt msg key` is bijective. -/
theorem otp_bijective {n : Nat} (msg : BitVec n) :
    Bijective (otpEncrypt msg) := by
  constructor
  · intro k1 k2 h
    have h1 : msg ^^^ (msg ^^^ k1) = msg ^^^ (msg ^^^ k2) := congrArg (msg ^^^ ·) h
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor,
        ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
    exact h1
  · intro ct
    refine ⟨msg ^^^ ct, ?_⟩
    unfold otpEncrypt
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Unconditional key-uniqueness theorem: for ANY plaintext `msg` and ANY ciphertext `ct`,
    there exists a UNIQUE key `k : BitVec n` mapping `msg ↦ ct`. Under a uniform key,
    every ciphertext has exact probability `2^(-n)` independent of `msg` (`I(M; C) = 0`). -/
theorem otp_unique_key {n : Nat} (msg ct : BitVec n) :
    ∃ k : BitVec n, otpEncrypt msg k = ct ∧ ∀ k' : BitVec n, otpEncrypt msg k' = ct → k' = k := by
  refine ⟨msg ^^^ ct, ?_, ?_⟩
  · unfold otpEncrypt
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · intro k hk
    have h1 : msg ^^^ (msg ^^^ k) = msg ^^^ ct := congrArg (msg ^^^ ·) hk
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
    exact h1

/-- Byte-slice One-Time Pad XOR matching `firmware/src/lib.rs` (`otp_xor_slice_zeroize`). -/
def otpXorList (msg key : List (BitVec 8)) : List (BitVec 8) :=
  List.zipWith (· ^^^ ·) msg key

theorem otpXorList_length (msg key : List (BitVec 8)) (hlen : msg.length = key.length) :
    (otpXorList msg key).length = msg.length := by
  unfold otpXorList
  simp [hlen]

theorem otpXorList_involutive (msg key : List (BitVec 8)) (hlen : msg.length = key.length) :
    otpXorList (otpXorList msg key) key = msg := by
  induction msg generalizing key with
  | nil =>
    cases key with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons m ms ih =>
    cases key with
    | nil => simp at hlen
    | cons k ks =>
      simp only [otpXorList, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      · exact ih ks (Nat.succ.inj hlen)

/-- Unique-key perfect secrecy for arbitrary-length byte messages (`List (BitVec 8)`). -/
theorem otpXorList_unique_key (msg ct : List (BitVec 8)) (hlen : msg.length = ct.length) :
    ∃ key : List (BitVec 8),
      (key.length = msg.length ∧ otpXorList msg key = ct) ∧
      ∀ key' : List (BitVec 8), key'.length = msg.length ∧ otpXorList msg key' = ct → key' = key := by
  induction msg generalizing ct with
  | nil =>
    cases ct with
    | nil =>
      refine ⟨[], ⟨rfl, rfl⟩, ?_⟩
      intro k ⟨hklen, _⟩
      cases k with
      | nil => rfl
      | cons _ _ => simp at hklen
    | cons _ _ => simp at hlen
  | cons m ms ih =>
    cases ct with
    | nil => simp at hlen
    | cons c cs =>
      rcases ih cs (Nat.succ.inj hlen) with ⟨ks, ⟨hkslen, hkseq⟩, huniq⟩
      refine ⟨(m ^^^ c) :: ks, ⟨by simp [hkslen], ?_⟩, ?_⟩
      · simp only [otpXorList, List.zipWith_cons_cons, List.cons.injEq]
        exact ⟨by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor], hkseq⟩
      · intro k ⟨hklen, hkeq⟩
        cases k with
        | nil => simp at hklen
        | cons k0 krest =>
          simp only [otpXorList, List.zipWith_cons_cons, List.cons.injEq] at hkeq
          have hk0 : k0 = m ^^^ c := by
            have h1 := congrArg (m ^^^ ·) hkeq.1
            rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
            exact h1
          have hkrest : krest = ks := huniq krest ⟨Nat.succ.inj hklen, hkeq.2⟩
          rw [hk0, hkrest]

/-! ### Part 2: Elementary Primality Theory & Machine-Checked Proof that `2^61 - 1` Is Prime -/

/-- Elementary definition of primality over `Nat` (self-contained, zero Mathlib dependency). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Stage-1 Mersenne prime `P61 = 2^61 - 1 = 2_305_843_009_213_693_951`
    matching `WC_PRIME` in `firmware/src/lib.rs`. -/
def P61 : Nat := 2 ^ 61 - 1

instance : NeZero P61 := ⟨by decide⟩

private theorem neZero_pos (p : Nat) [NeZero p] : 0 < p :=
  Nat.pos_of_ne_zero (NeZero.ne p)

private theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1

private theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((isPrime_coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

private theorem isPrime_not_dvd_of_lt {p a : Nat} (hpos : 0 < a) (hlt : a < p) :
    ¬ (p ∣ a) := by
  intro hd
  have hle : p ≤ a := Nat.le_of_dvd hpos hd
  omega

/-- Self-contained binomial coefficients for Freshman's Dream / Fermat's Little Theorem. -/
private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_gt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom, ih j (by omega), ih (j + 1) (by omega), Nat.add_zero]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_gt m (m + 1) (Nat.lt_succ_self m), Nat.add_zero]

private theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih]
    omega

private theorem mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ j => simp [binom]
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, binom_one, binom, Nat.mul_one]
      omega
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      have hlhs : (j + 2) * binom (m + 2) (j + 2) =
                  (j + 2) * binom (m + 1) (j + 1) + (j + 2) * binom (m + 1) (j + 2) := by
        simp only [binom, Nat.mul_add]
      have hterm1 : (j + 2) * binom (m + 1) (j + 1) =
                    (j + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) := by
        rw [show j + 2 = (j + 1) + 1 by rfl, Nat.add_mul, Nat.one_mul]
      have hrhs : (m + 2) * binom (m + 1) (j + 1) =
                  (m + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) := by
        rw [show m + 2 = (m + 1) + 1 by rfl, Nat.add_mul, Nat.one_mul]
      have hrhs1 : (m + 1) * binom (m + 1) (j + 1) =
                   (m + 1) * binom m j + (m + 1) * binom m (j + 1) := by
        simp only [binom, Nat.mul_add]
      rw [hlhs, hterm1, h1, h2, hrhs, hrhs1]
      omega

private theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hpos : 0 < k) (hlt : k < p) :
    p ∣ binom p k := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmul : (j + 1) * binom (m + 1) (j + 1) = (m + 1) * binom m j := mul_binom_succ m j
  have hdvd : (m + 1) ∣ (j + 1) * binom (m + 1) (j + 1) := ⟨binom m j, hmul⟩
  rcases isPrime_dvd_mul hp hdvd with h1 | h2
  · exact absurd h1 (isPrime_not_dvd_of_lt hpos hlt)
  · exact h2

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * sumRange f n = sumRange (fun i => c * f i) n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_shift (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange] at ih ⊢
    omega

private theorem dvd_sumRange {p : Nat} {f : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → p ∣ f i) : p ∣ sumRange f n := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h m (Nat.lt_succ_self m))

private theorem binomial_expansion_one (a n : Nat) :
    (a + 1) ^ n = sumRange (fun k => binom n k * a ^ k) (n + 1) := by
  induction n with
  | zero => simp [sumRange, binom]
  | succ m ih =>
    have hpow : (a + 1) ^ (m + 1) = a * (a + 1) ^ m + (a + 1) ^ m := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    rw [hpow, ih, sumRange_mul_left]
    have h1 : sumRange (fun k => a * (binom m k * a ^ k)) (m + 1) =
              sumRange (fun k => binom m k * a ^ (k + 1)) (m + 1) := by
      congr 1; funext k
      rw [Nat.pow_succ, Nat.mul_comm (a ^ k) a, ← Nat.mul_assoc, Nat.mul_comm a (binom m k), Nat.mul_assoc]
    rw [h1]
    have h2 : sumRange (fun k => binom (m + 1) k * a ^ k) (m + 2) =
              1 + sumRange (fun k => (binom m k + binom m (k + 1)) * a ^ (k + 1)) (m + 1) := by
      rw [sumRange_shift]
      simp [binom]
    rw [h2]
    have h3 : sumRange (fun k => (binom m k + binom m (k + 1)) * a ^ (k + 1)) (m + 1) =
              sumRange (fun k => binom m k * a ^ (k + 1)) (m + 1) +
              sumRange (fun k => binom m (k + 1) * a ^ (k + 1)) (m + 1) := by
      rw [← sumRange_add]
      congr 1; funext k; rw [Nat.add_mul]
    rw [h3]
    have h4 : sumRange (fun k => binom m k * a ^ k) (m + 1) =
              1 + sumRange (fun k => binom m (k + 1) * a ^ (k + 1)) m := by
      rw [sumRange_shift]
      simp [binom]
    have h5 : sumRange (fun k => binom m (k + 1) * a ^ (k + 1)) (m + 1) =
              sumRange (fun k => binom m (k + 1) * a ^ (k + 1)) m := by
      simp only [sumRange, binom_gt m (m + 1) (Nat.lt_succ_self m), Nat.zero_mul, Nat.add_zero]
    rw [h4, h5]
    omega

private theorem freshmans_dream_one {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp.1
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [binomial_expansion_one a p]
  have hsplit : sumRange (fun k => binom p k * a ^ k) (p + 1) =
                (1 + a ^ p) + sumRange (fun k => binom p (k + 1) * a ^ (k + 1)) m := by
    have hlast : sumRange (fun k => binom p k * a ^ k) (p + 1) =
                 sumRange (fun k => binom p k * a ^ k) p + binom p p * a ^ p := rfl
    rw [hlast, binom_self, Nat.one_mul, hm, sumRange_shift]
    simp only [binom, Nat.pow_zero, Nat.mul_one]
    omega
  rw [hsplit]
  have hdvd : p ∣ sumRange (fun k => binom p (k + 1) * a ^ (k + 1)) m := by
    apply dvd_sumRange
    intro i hi
    exact Nat.dvd_mul_right_of_dvd (prime_dvd_binom hp (Nat.succ_pos i) (by omega)) _
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Nat.add_comm 1 (a ^ p), Nat.add_mul_mod_self_left]

private theorem fermat_pow_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hpos : 0 < p := isPrime_pos hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    simp [Nat.zero_pow (Nat.succ_pos m)]
  | succ k ih =>
    rw [freshmans_dream_one hp k]
    rw [Nat.add_mod, ih, ← Nat.add_mod]

private theorem dvd_sub_of_mod_eq {x y p : Nat} (hle : y ≤ x) (hmod : x % p = y % p) :
    p ∣ (x - y) := by
  have hx : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
  have hy : y = p * (y / p) + y % p := (Nat.div_add_mod y p).symm
  refine ⟨x / p - y / p, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- **Fermat's Little Theorem** (self-contained kernel proof): for any prime `p` and `a` with `¬ (p ∣ a)`,
    `a ^ (p - 1) ≡ 1 (mod p)`. -/
theorem fermat_little_theorem {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have h1 : a ^ p % p = a % p := fermat_pow_mod hp a
  have hpow : a ^ p = a * a ^ (p - 1) := by
    have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp.1
    conv => lhs; rw [show p = (p - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at h1
  have hapos : 0 < a := by
    cases a with
    | zero => exact absurd (Nat.dvd_zero p) hnd
    | succ _ => exact Nat.succ_pos _
  have hpowpos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a hapos
  have hle : a ≤ a * a ^ (p - 1) := Nat.le_mul_of_pos_right a hpowpos
  have hsub : p ∣ a * (a ^ (p - 1) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    exact dvd_sub_of_mod_eq hle h1
  have hdvd : p ∣ (a ^ (p - 1) - 1) :=
    (isPrime_coprime_of_not_dvd hp hnd).dvd_of_dvd_mul_left hsub
  rcases hdvd with ⟨q, hq⟩
  have heq : a ^ (p - 1) = 1 + p * q := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1)]

/-- Structurally recursive base-16 fast modular exponentiation (only 16 steps for 64-bit exponents). -/
def modPow16 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let r1  := modPow16 fuel a (e / 16) m
      let r2  := (r1 * r1) % m
      let r4  := (r2 * r2) % m
      let r8  := (r4 * r4) % m
      let r16 := (r8 * r8) % m
      (r16 * (a ^ (e % 16) % m)) % m

theorem modPow16_eq (fuel a e m : Nat) (hf : e < 16 ^ fuel) :
    modPow16 fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simp at hf; omega
    subst he; rfl
  | succ f ih =>
    unfold modPow16
    cases e with
    | zero => simp
    | succ k =>
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte]
      have hdiv_lt : (k + 1) / 16 < 16 ^ f := by
        have : 16 ^ (f + 1) = 16 * 16 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [ih ((k + 1) / 16) hdiv_lt]
      have h2 : (a ^ ((k + 1) / 16) % m * (a ^ ((k + 1) / 16) % m)) % m =
                a ^ (2 * ((k + 1) / 16)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]
      have h4 : (a ^ (2 * ((k + 1) / 16)) % m * (a ^ (2 * ((k + 1) / 16)) % m)) % m =
                a ^ (4 * ((k + 1) / 16)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add]; congr 2; omega
      have h8 : (a ^ (4 * ((k + 1) / 16)) % m * (a ^ (4 * ((k + 1) / 16)) % m)) % m =
                a ^ (8 * ((k + 1) / 16)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add]; congr 2; omega
      have h16 : (a ^ (8 * ((k + 1) / 16)) % m * (a ^ (8 * ((k + 1) / 16)) % m)) % m =
                 a ^ (16 * ((k + 1) / 16)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add]; congr 2; omega
      rw [h2, h4, h8, h16, ← Nat.mul_mod, ← Nat.pow_add]
      congr 2
      omega

/-! #### Pocklington Primality Criterion (4 Distinct Prime Factors of `p - 1`) -/

private theorem exists_prime_factor_le_sqrt {n : Nat} (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) :
    ∃ r, IsPrime r ∧ r ∣ n ∧ r * r ≤ n := by
  have hEx : ∃ d, 1 < d ∧ d < n ∧ d ∣ n := by
    unfold IsPrime at hcomp
    have hnotall : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun hall => hcomp ⟨hn, hall⟩
    have hdec : ∀ k, (∀ d, 1 < d → d < k → ¬ (d ∣ n)) ∨ (∃ d, 1 < d ∧ d < k ∧ d ∣ n) := by
      intro k
      induction k with
      | zero => exact Or.inl fun _ _ h => by omega
      | succ j ih =>
        rcases ih with hno | hex
        · by_cases h1 : 1 < j ∧ j ∣ n
          · exact Or.inr ⟨j, h1.1, Nat.lt_succ_self j, h1.2⟩
          · left
            intro d hd1 hdj hdvd
            by_cases heq : d = j
            · subst heq; exact h1 ⟨hd1, hdvd⟩
            · exact hno d hd1 (by omega) hdvd
        · rcases hex with ⟨d, h1, h2, h3⟩
          exact Or.inr ⟨d, h1, Nat.lt_succ_of_lt h2, h3⟩
    rcases hdec n with hno | hex
    · exfalso
      apply hnotall
      intro d hdvd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases h2 : d = n
        · exact Or.inr h2
        · exact absurd hdvd (hno d (by omega) (by omega))
    · exact hex
  have hMin : ∀ k, (∃ d, 1 < d ∧ d ≤ k ∧ d ∣ n) →
      ∃ r, 1 < r ∧ r ≤ k ∧ r ∣ n ∧ ∀ d, 1 < d → d < r → ¬ (d ∣ n) := by
    intro k
    induction k with
    | zero => intro ⟨d, h1, h2, _⟩; omega
    | succ j ih =>
      intro hex
      by_cases hprev : ∃ d, 1 < d ∧ d ≤ j ∧ d ∣ n
      · rcases ih hprev with ⟨r, hr1, hrj, hrd, hmin⟩
        exact ⟨r, hr1, Nat.le_succ_of_le hrj, hrd, hmin⟩
      · rcases hex with ⟨d, hd1, hdle, hdd⟩
        have hdj : d = j + 1 := Classical.byContradiction fun hne =>
          hprev ⟨d, hd1, by omega, hdd⟩
        subst hdj
        refine ⟨j + 1, hd1, Nat.le_refl _, hdd, ?_⟩
        intro t ht1 htlt htd
        exact hprev ⟨t, ht1, by omega, htd⟩
  rcases hEx with ⟨d0, hd01, hd0lt, hd0d⟩
  rcases hMin (n - 1) ⟨d0, hd01, by omega, hd0d⟩ with ⟨r, hr1, hrle, hrdvd, hrmin⟩
  refine ⟨r, ?_, hrdvd, ?_⟩
  · refine ⟨by omega, ?_⟩
    intro t htd
    have htpos : 0 < t := Nat.pos_of_dvd_of_pos htd (by omega)
    have htle : t ≤ r := Nat.le_of_dvd (by omega) htd
    by_cases h1 : t = 1
    · exact Or.inl h1
    · by_cases h2 : t = r
      · exact Or.inr h2
      · exfalso
        exact hrmin t (by omega) (by omega) (Nat.dvd_trans htd hrdvd)
  · rcases hrdvd with ⟨s, hs⟩
    have hs1 : 1 < s := by
      cases s with
      | zero => simp at hs; omega
      | succ s' =>
        cases s' with
        | zero => simp at hs; omega
        | succ _ => omega
    have hrs : r ≤ s := Classical.byContradiction fun hlt =>
      hrmin s hs1 (by omega) ⟨r, by rw [Nat.mul_comm]; exact hs⟩
    exact hs ▸ Nat.mul_le_mul_left r hrs

private theorem exists_mult_order {a r N : Nat} (hN : 0 < N) (hpow : a ^ N % r = 1) :
    ∃ m, 0 < m ∧ m ≤ N ∧ a ^ m % r = 1 ∧ ∀ k, 0 < k → k < m → a ^ k % r ≠ 1 := by
  have hMin : ∀ b, (∃ k, 0 < k ∧ k ≤ b ∧ a ^ k % r = 1) →
      ∃ m, 0 < m ∧ m ≤ b ∧ a ^ m % r = 1 ∧ ∀ k, 0 < k → k < m → a ^ k % r ≠ 1 := by
    intro b
    induction b with
    | zero => intro ⟨k, h1, h2, _⟩; omega
    | succ j ih =>
      intro hex
      by_cases hprev : ∃ k, 0 < k ∧ k ≤ j ∧ a ^ k % r = 1
      · rcases ih hprev with ⟨m, hm1, hmj, hmp, hmin⟩
        exact ⟨m, hm1, Nat.le_succ_of_le hmj, hmp, hmin⟩
      · rcases hex with ⟨k, hk1, hkle, hkp⟩
        have hkj : k = j + 1 := Classical.byContradiction fun hne =>
          hprev ⟨k, hk1, by omega, hkp⟩
        subst hkj
        refine ⟨j + 1, hk1, Nat.le_refl _, hkp, ?_⟩
        intro t ht1 htlt htp
        exact hprev ⟨t, ht1, by omega, htp⟩
  exact hMin N ⟨N, hN, Nat.le_refl N, hpow⟩

private theorem mult_order_dvd {a r m k : Nat} (hr : 2 ≤ r)
    (hmpos : 0 < m) (hmpow : a ^ m % r = 1)
    (hmin : ∀ t, 0 < t → t < m → a ^ t % r ≠ 1)
    (hkpow : a ^ k % r = 1) : m ∣ k := by
  have hrem : a ^ (k % m) % r = 1 := by
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    have h1 : a ^ k % r = ((a ^ (m * (k / m)) % r) * (a ^ (k % m) % r)) % r := by
      conv => lhs; rw [hdiv, Nat.pow_add]
      rw [Nat.mul_mod]
    have h2 : a ^ (m * (k / m)) % r = 1 := by
      rw [Nat.pow_mul]
      have hpow1 : ∀ e, (a ^ m) ^ e % r = 1 := by
        intro e
        induction e with
        | zero => rw [Nat.pow_zero]; exact Nat.mod_eq_of_lt (by omega)
        | succ e' ihe =>
          rw [Nat.pow_succ, Nat.mul_mod, ihe, hmpow]
          simp [Nat.mod_eq_of_lt (by omega : 1 < r)]
      exact hpow1 (k / m)
    rw [h2, Nat.one_mul, Nat.mod_mod] at h1
    rw [← h1, hkpow]
  have hlt : k % m < m := Nat.mod_lt k hmpos
  cases hmod : k % m with
  | zero => exact Nat.dvd_of_mod_eq_zero hmod
  | succ t =>
    exfalso
    rw [hmod] at hrem hlt
    exact hmin (t + 1) (Nat.succ_pos t) hlt hrem

private theorem coprime_mul_dvd {a b c : Nat} (hcop : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := hcop.symm.dvd_of_dvd_mul_left hb
  rcases hbk with ⟨j, rfl⟩
  exact ⟨j, by rw [Nat.mul_assoc]⟩

/-- Pocklington Primality Criterion for 4 pairwise-coprime prime factors `q1, q2, q3, q4` of `p - 1`
    whose product `F = q1 * q2 * q3 * q4` satisfies `F * F > p`. -/
theorem pocklington_prime_4 {p a q1 q2 q3 q4 : Nat}
    (hp2 : 2 ≤ p)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hq3 : IsPrime q3) (hq4 : IsPrime q4)
    (hc12 : Nat.Coprime q1 q2) (hc13 : Nat.Coprime q1 q3) (hc14 : Nat.Coprime q1 q4)
    (hc23 : Nat.Coprime q2 q3) (hc24 : Nat.Coprime q2 q4) (hc34 : Nat.Coprime q3 q4)
    (hd1 : q1 ∣ p - 1) (hd2 : q2 ∣ p - 1) (hd3 : q3 ∣ p - 1) (hd4 : q4 ∣ p - 1)
    (hFsq : p < (q1 * q2 * q3 * q4) * (q1 * q2 * q3 * q4))
    (hFermat : a ^ (p - 1) % p = 1)
    (hg1 : Nat.gcd (a ^ ((p - 1) / q1) % p - 1) p = 1)
    (hg2 : Nat.gcd (a ^ ((p - 1) / q2) % p - 1) p = 1)
    (hg3 : Nat.gcd (a ^ ((p - 1) / q3) % p - 1) p = 1)
    (hg4 : Nat.gcd (a ^ ((p - 1) / q4) % p - 1) p = 1) :
    IsPrime p := Classical.byContradiction fun hnot => by
  rcases exists_prime_factor_le_sqrt hp2 hnot with ⟨r, hrPrime, hrdvd, hrsq⟩
  have hr2 : 2 ≤ r := hrPrime.1
  have hrpow : a ^ (p - 1) % r = 1 := by
    rcases hrdvd with ⟨k, hk⟩
    have hmod : (a ^ (p - 1) % p) % r = a ^ (p - 1) % r := by
      rw [hk]; exact Nat.mod_mul_right_mod _ r k
    rw [← hmod, hFermat, Nat.mod_eq_of_lt (by omega)]
  have hnd : ¬ (r ∣ a) := by
    intro hra
    have hpm : a ^ (p - 1) % r = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, p - 1 = j + 1 := ⟨p - 2, by omega⟩
      rw [hj, Nat.pow_succ]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hra _)
    omega
  have hrFermat : a ^ (r - 1) % r = 1 := fermat_little_theorem hrPrime hnd
  rcases exists_mult_order (by omega : 0 < p - 1) hrpow with ⟨m, hmpos, _, hmpow, hmmin⟩
  have hmdvd_p : m ∣ p - 1 := mult_order_dvd hr2 hmpos hmpow hmmin hrpow
  have hmdvd_r : m ∣ r - 1 := mult_order_dvd hr2 hmpos hmpow hmmin hrFermat
  have hmle : m ≤ r - 1 := Nat.le_of_dvd (by omega) hmdvd_r
  have hfactor : ∀ q, IsPrime q → q ∣ p - 1 →
      Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1 → q ∣ m := by
    intro q hqPrime hqdvd hgcd
    exact Classical.byContradiction fun hqnm => by
      have hcop : Nat.Coprime q m := isPrime_coprime_of_not_dvd hqPrime hqnm
      have hmul : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' hqdvd
      have hmdvd_q : m ∣ (p - 1) / q := by
        rw [← hmul] at hmdvd_p
        exact hcop.symm.dvd_of_dvd_mul_left hmdvd_p
      rcases hmdvd_q with ⟨t, ht⟩
      have hpow_r : a ^ ((p - 1) / q) % r = 1 := by
        rw [ht, Nat.pow_mul]
        have h1 : ∀ e, (a ^ m) ^ e % r = 1 := by
          intro e
          induction e with
          | zero => rw [Nat.pow_zero]; exact Nat.mod_eq_of_lt (by omega)
          | succ e' ihe =>
            rw [Nat.pow_succ, Nat.mul_mod, ihe, hmpow]
            simp [Nat.mod_eq_of_lt (by omega : 1 < r)]
        exact h1 t
      have hval_mod_r : (a ^ ((p - 1) / q) % p) % r = 1 := by
        rcases hrdvd with ⟨k, hk⟩
        have : (a ^ ((p - 1) / q) % p) % r = a ^ ((p - 1) / q) % r := by
          rw [hk]; exact Nat.mod_mul_right_mod _ r k
        rw [this, hpow_r]
      have hge1 : 1 ≤ a ^ ((p - 1) / q) % p := Classical.byContradiction fun h0 => by
        have hz : a ^ ((p - 1) / q) % p = 0 := by omega
        rw [hz, Nat.zero_mod] at hval_mod_r
        omega
      have hrdvd_sub : r ∣ (a ^ ((p - 1) / q) % p - 1) :=
        dvd_sub_of_mod_eq hge1 (by rw [hval_mod_r, Nat.mod_eq_of_lt (by omega)])
      have hrdvd_gcd : r ∣ Nat.gcd (a ^ ((p - 1) / q) % p - 1) p :=
        Nat.dvd_gcd hrdvd_sub hrdvd
      rw [hgcd] at hrdvd_gcd
      have := Nat.le_of_dvd (by decide) hrdvd_gcd
      omega
  have hm1 : q1 ∣ m := hfactor q1 hq1 hd1 hg1
  have hm2 : q2 ∣ m := hfactor q2 hq2 hd2 hg2
  have hm3 : q3 ∣ m := hfactor q3 hq3 hd3 hg3
  have hm4 : q4 ∣ m := hfactor q4 hq4 hd4 hg4
  have hm12 : q1 * q2 ∣ m := coprime_mul_dvd hc12 hm1 hm2
  have hc12_3 : Nat.Coprime (q1 * q2) q3 := Nat.Coprime.mul_left hc13 hc23
  have hm123 : q1 * q2 * q3 ∣ m := coprime_mul_dvd hc12_3 hm12 hm3
  have hc123_4 : Nat.Coprime (q1 * q2 * q3) q4 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left hc14 hc24) hc34
  have hmF : q1 * q2 * q3 * q4 ∣ m := coprime_mul_dvd hc123_4 hm123 hm4
  have hFle : q1 * q2 * q3 * q4 ≤ m := Nat.le_of_dvd hmpos hmF
  have hFlt : q1 * q2 * q3 * q4 < r := by omega
  have hFsq_lt : (q1 * q2 * q3 * q4) * (q1 * q2 * q3 * q4) < r * r :=
    Nat.mul_lt_mul_of_lt_of_lt hFlt hFlt
  omega

/-- Decidable `O(√p)` small-prime checker (certified sound via `exists_prime_factor_le_sqrt`). -/
private def noDivisorBelow (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | k + 1 => (n % k != 0) && noDivisorBelow n k

private theorem noDivisorBelow_sound (n k : Nat) (h : noDivisorBelow n k = true) :
    ∀ d, 1 < d → d < k → ¬ (d ∣ n) := by
  induction k with
  | zero => intro _ _ hlt; omega
  | succ j ih =>
    intro d hd1 hdlt hdvd
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero => omega
      | succ j'' =>
        simp only [noDivisorBelow, Bool.and_eq_true, bne_iff_ne] at h
        by_cases heq : d = j'' + 2
        · subst heq
          exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih h.2 d hd1 (by omega) hdvd

private theorem isPrime_of_sqrt_check (p b : Nat) (hp2 : 2 ≤ p) (hb : p < b * b)
    (hchk : noDivisorBelow p b = true) : IsPrime p :=
  Classical.byContradiction fun hnot => by
    rcases exists_prime_factor_le_sqrt hp2 hnot with ⟨r, hrPrime, hrdvd, hrsq⟩
    have hrlt : r < b := Classical.byContradiction fun hge => by
      have hle : b ≤ r := by omega
      have : b * b ≤ r * r := Nat.mul_le_mul hle hle
      omega
    exact noDivisorBelow_sound p b hchk r (Nat.lt_of_lt_of_le (by decide : 1 < 2) hrPrime.1) hrlt hrdvd

private theorem prime_61   : IsPrime 61   := isPrime_of_sqrt_check 61   8  (by decide) (by decide) (by decide)
private theorem prime_151  : IsPrime 151  := isPrime_of_sqrt_check 151  13 (by decide) (by decide) (by decide)
private theorem prime_331  : IsPrime 331  := isPrime_of_sqrt_check 331  19 (by decide) (by decide) (by decide)
private theorem prime_1321 : IsPrime 1321 := isPrime_of_sqrt_check 1321 37 (by decide) (by decide) (by decide)

/-- **Machine-Checked Primality of the Stage-1 Mersenne Prime `P61 = 2^61 - 1`**.
    Certified with zero `sorry`, zero custom axioms, and zero `ofReduceBool` via Pocklington's
    criterion (`g = 37`, `F = 61 * 151 * 331 * 1321`, `F^2 > 2^61 - 1`). -/
theorem p61_prime : IsPrime P61 := by
  have h61val : 37 ^ ((P61 - 1) / 61) % P61 = 35184372088832 := by
    rw [← modPow16_eq 14 37 ((P61 - 1) / 61) P61 (by decide)]
    decide
  apply pocklington_prime_4 (a := 37) (q1 := 61) (q2 := 151) (q3 := 331) (q4 := 1321)
  · decide
  · exact prime_61
  · exact prime_151
  · exact prime_331
  · exact prime_1321
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ⟨37800705069076950, by decide⟩
  · exact ⟨15270483504726450, by decide⟩
  · exact ⟨6966293079195450, by decide⟩
  · exact ⟨1745528394559950, by decide⟩
  · decide
  · have h61 : P61 - 1 = ((P61 - 1) / 61) * 61 := by decide
    have hpowmod : ∀ (x e m : Nat), x ^ e % m = (x % m) ^ e % m := by
      intro x e m
      induction e with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.mul_mod_mod]
    rw [h61, Nat.pow_mul, hpowmod, h61val, ← modPow16_eq 2 35184372088832 61 P61 (by decide)]
    decide
  · rw [h61val]; decide
  · rw [← modPow16_eq 15 37 ((P61 - 1) / 151) P61 (by decide)]; decide
  · rw [← modPow16_eq 15 37 ((P61 - 1) / 331) P61 (by decide)]; decide
  · rw [← modPow16_eq 15 37 ((P61 - 1) / 1321) P61 (by decide)]; decide

/-! ### Part 3: Prime Field $\mathbb{F}_p$ Arithmetic & Wegman–Carter Universal-Hash MAC -/

/-- Prime field addition in `Fin p`. -/
def fpAdd (p : Nat) [NeZero p] (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (neZero_pos p)⟩

/-- Prime field subtraction in `Fin p`. -/
def fpSub (p : Nat) [NeZero p] (a b : Fin p) : Fin p :=
  ⟨(a.val + (p - b.val)) % p, Nat.mod_lt _ (neZero_pos p)⟩

/-- Prime field multiplication in `Fin p`. -/
def fpMul (p : Nat) [NeZero p] (a b : Fin p) : Fin p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (neZero_pos p)⟩

/-- Prime field multiplicative inverse via Fermat's Little Theorem (`a ^ (p - 2) mod p`). -/
def fpInv (p : Nat) [NeZero p] (a : Fin p) : Fin p :=
  ⟨a.val ^ (p - 2) % p, Nat.mod_lt _ (neZero_pos p)⟩

private theorem add_mod_cancel_right (p : Nat) [NeZero p] {x y z : Nat}
    (h : (x + z) % p = (y + z) % p) : x % p = y % p := by
  have h1 : ((x + z) + (p - z % p)) % p = ((y + z) + (p - z % p)) % p := by
    rw [Nat.add_mod (x + z), h, ← Nat.add_mod (y + z)]
  have hzlt : z % p < p := Nat.mod_lt z (neZero_pos p)
  have hzdiv : z = p * (z / p) + z % p := (Nat.div_add_mod z p).symm
  have hp1 : p * (z / p + 1) = p * (z / p) + p := by rw [Nat.mul_add, Nat.mul_one]
  have hx' : (x + z) + (p - z % p) = x + p * (z / p + 1) := by omega
  have hy' : (y + z) + (p - z % p) = y + p * (z / p + 1) := by omega
  rw [hx', hy', Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
  exact h1

private theorem fpAdd_sub_cancel (p : Nat) [NeZero p] (a b : Fin p) :
    fpAdd p (fpSub p a b) b = a := by
  apply Fin.ext
  simp only [fpAdd, fpSub]
  have hb : b.val < p := b.isLt
  have ha : a.val < p := a.isLt
  rw [Nat.mod_add_mod]
  have h : a.val + (p - b.val) + b.val = a.val + p := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem fpSub_add_cancel (p : Nat) [NeZero p] (a b : Fin p) :
    fpSub p (fpAdd p a b) b = a := by
  apply Fin.ext
  simp only [fpAdd, fpSub]
  have hb : b.val < p := b.isLt
  have ha : a.val < p := a.isLt
  rw [Nat.mod_add_mod]
  have h : a.val + b.val + (p - b.val) = a.val + p := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem fpSub_eq_zero_iff (p : Nat) [NeZero p] (a b : Fin p) :
    (fpSub p a b).val = 0 ↔ a = b := by
  have ha : a.val < p := a.isLt
  have hb : b.val < p := b.isLt
  constructor
  · intro h
    simp only [fpSub] at h
    apply Fin.ext
    by_cases hle : b.val ≤ a.val
    · have h1 : a.val + (p - b.val) = (a.val - b.val) + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro h; subst h
    simp only [fpSub]
    have h1 : a.val + (p - a.val) = p := by omega
    rw [h1, Nat.mod_self]

private theorem fpMul_inv_right {p : Nat} [NeZero p] (hp : IsPrime p) (a : Fin p) (ha : a.val ≠ 0) :
    (a.val * (fpInv p a).val) % p = 1 := by
  simp only [fpInv]
  rw [Nat.mul_mod_mod]
  have hp2 : 2 ≤ p := hp.1
  have hpow : a.val * a.val ^ (p - 2) = a.val ^ (p - 1) := by
    conv => rhs; rw [show p - 1 = (p - 2) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have hnd : ¬ (p ∣ a.val) := isPrime_not_dvd_of_lt (Nat.pos_of_ne_zero ha) a.isLt
  exact fermat_little_theorem hp hnd

private theorem fpMul_sub_distrib (p : Nat) [NeZero p] (k m1 m2 : Fin p) :
    fpSub p (fpMul p k m1) (fpMul p k m2) = fpMul p k (fpSub p m1 m2) := by
  apply Fin.ext
  simp only [fpSub, fpMul]
  have hm2 : m2.val < p := m2.isLt
  have hkm2 : (k.val * m2.val) % p < p := Nat.mod_lt _ (neZero_pos p)
  rw [Nat.mod_add_mod, Nat.mul_mod_mod]
  apply add_mod_cancel_right p (z := k.val * m2.val)
  have hd : k.val * m2.val = p * (k.val * m2.val / p) + (k.val * m2.val) % p :=
    (Nat.div_add_mod (k.val * m2.val) p).symm
  have hp1 : p * (k.val * m2.val / p + 1) = p * (k.val * m2.val / p) + p := by
    rw [Nat.mul_add, Nat.mul_one]
  have hlhs : (k.val * m1.val + (p - k.val * m2.val % p)) + k.val * m2.val =
              k.val * m1.val + p * (k.val * m2.val / p + 1) := by omega
  have hrhs : k.val * (m1.val + (p - m2.val)) + k.val * m2.val =
              k.val * m1.val + k.val * p := by
    rw [← Nat.mul_add]
    have : m1.val + (p - m2.val) + m2.val = m1.val + p := by omega
    rw [this, Nat.mul_add]
  rw [hlhs, hrhs, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right]

private theorem fpSub_add_both_right (p : Nat) [NeZero p] (x y z : Fin p) :
    fpSub p (fpAdd p x z) (fpAdd p y z) = fpSub p x y := by
  apply Fin.ext
  simp only [fpSub, fpAdd]
  have hzlt : (y.val + z.val) % p < p := Nat.mod_lt _ (neZero_pos p)
  have hylt : y.val < p := y.isLt
  apply add_mod_cancel_right p (z := y.val + z.val)
  have hd : y.val + z.val = p * ((y.val + z.val) / p) + (y.val + z.val) % p :=
    (Nat.div_add_mod _ p).symm
  have hp1 : p * ((y.val + z.val) / p + 1) = p * ((y.val + z.val) / p) + p := by
    rw [Nat.mul_add, Nat.mul_one]
  have hlhs : ((x.val + z.val) % p + (p - (y.val + z.val) % p)) + (y.val + z.val) =
              (x.val + z.val) % p + p * ((y.val + z.val) / p + 1) := by omega
  have hrhs : (x.val + (p - y.val)) + (y.val + z.val) = (x.val + z.val) + p := by omega
  rw [hlhs, hrhs, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mod_right]

/-- **Wegman–Carter Universal-Hash MAC** over $\mathbb{F}_p$:
    `wcMac p k1 k2 m = (k1 * m + k2) mod p`. -/
def wcMac (p : Nat) [NeZero p] (k1 k2 m : Fin p) : Fin p :=
  fpAdd p (fpMul p k1 m) k2

/-- Concrete Stage-1 Wegman–Carter MAC over the Mersenne prime field $\mathbb{F}_{2^{61}-1}$,
    matching `wc_mac_block` in `firmware/src/lib.rs`. -/
def wcMac61 (k1 k2 m : Fin P61) : Fin P61 :=
  wcMac P61 k1 k2 m

/-- Single-message uniformity: for ANY `p`, `k1`, `m`, and target tag `t`, there is a UNIQUE
    masking key `k2` such that `wcMac p k1 k2 m = t`. -/
theorem wcMac_single_uniform (p : Nat) [NeZero p] (k1 m t : Fin p) :
    ∃ k2 : Fin p, wcMac p k1 k2 m = t ∧ ∀ k2' : Fin p, wcMac p k1 k2' m = t → k2' = k2 := by
  refine ⟨fpSub p t (fpMul p k1 m), ?_, ?_⟩
  · unfold wcMac
    have hcomm : fpAdd p (fpMul p k1 m) (fpSub p t (fpMul p k1 m)) =
                 fpAdd p (fpSub p t (fpMul p k1 m)) (fpMul p k1 m) := by
      apply Fin.ext; simp [fpAdd, Nat.add_comm]
    rw [hcomm, fpAdd_sub_cancel]
  · intro k2 hk2
    unfold wcMac at hk2
    have hcomm : fpAdd p k2 (fpMul p k1 m) = t := by
      rw [← hk2]; apply Fin.ext; simp [fpAdd, Nat.add_comm]
    rw [← hcomm, fpSub_add_cancel]

/-- **Wegman–Carter Exact Strongly Universal₂ Theorem (Zero Computational Assumptions)**:
    For ANY prime `p`, ANY two distinct messages `m1 ≠ m2 : Fin p`, and ANY target tags
    `t1, t2 : Fin p`, there exists a **UNIQUE** key pair `(k1, k2) : Fin p × Fin p` mapping
    `m1 ↦ t1` and `m2 ↦ t2`.
    Consequence: even an unbounded `P = NP` or `P = BQP` adversary given a valid `(m1, t1)` pair
    has exact forgery probability `1 / p` on any fresh message `m2 ≠ m1`. -/
theorem wcMac_universal_unique_key (p : Nat) [NeZero p] (hp : IsPrime p)
    (m1 m2 t1 t2 : Fin p) (hne : m1 ≠ m2) :
    ∃ k : Fin p × Fin p,
      (wcMac p k.1 k.2 m1 = t1 ∧ wcMac p k.1 k.2 m2 = t2) ∧
      ∀ k' : Fin p × Fin p,
        (wcMac p k'.1 k'.2 m1 = t1 ∧ wcMac p k'.1 k'.2 m2 = t2) → k' = k := by
  let dm : Fin p := fpSub p m1 m2
  let dt : Fin p := fpSub p t1 t2
  have hdm_nz : dm.val ≠ 0 := fun h0 => hne ((fpSub_eq_zero_iff p m1 m2).mp h0)
  let k1Star : Fin p := fpMul p dt (fpInv p dm)
  let k2Star : Fin p := fpSub p t1 (fpMul p k1Star m1)
  have hk1_dm : fpMul p k1Star dm = dt := by
    apply Fin.ext
    simp only [k1Star, fpMul]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (fpInv p dm).val dm.val,
        Nat.mul_mod dt.val, fpMul_inv_right hp dm hdm_nz, Nat.mul_one,
        Nat.mod_mod, Nat.mod_eq_of_lt dt.isLt]
  have h1Star : wcMac p k1Star k2Star m1 = t1 := by
    unfold wcMac
    have hcomm : fpAdd p (fpMul p k1Star m1) k2Star = fpAdd p k2Star (fpMul p k1Star m1) := by
      apply Fin.ext; simp [fpAdd, Nat.add_comm]
    rw [hcomm]
    exact fpAdd_sub_cancel p t1 (fpMul p k1Star m1)
  refine ⟨(k1Star, k2Star), ⟨h1Star, ?_⟩, ?_⟩
  · -- Verify wcMac p k1Star k2Star m2 = t2
    have hdiff : fpSub p (wcMac p k1Star k2Star m1) (wcMac p k1Star k2Star m2) =
                 fpSub p (fpMul p k1Star m1) (fpMul p k1Star m2) :=
      fpSub_add_both_right p (fpMul p k1Star m1) (fpMul p k1Star m2) k2Star
    rw [h1Star, fpMul_sub_distrib, hk1_dm] at hdiff
    have h1' : fpAdd p (fpSub p t1 (wcMac p k1Star k2Star m2)) (wcMac p k1Star k2Star m2) =
               fpAdd p dt (wcMac p k1Star k2Star m2) := congrArg (fpAdd p · _) hdiff
    rw [fpAdd_sub_cancel] at h1'
    have h2' : fpAdd p dt t2 = t1 := fpAdd_sub_cancel p t1 t2
    have h3' : fpAdd p dt (wcMac p k1Star k2Star m2) = fpAdd p dt t2 := h1'.symm.trans h2'.symm
    have hcommL : fpAdd p dt (wcMac p k1Star k2Star m2) = fpAdd p (wcMac p k1Star k2Star m2) dt := by
      apply Fin.ext; simp [fpAdd, Nat.add_comm]
    have hcommR : fpAdd p dt t2 = fpAdd p t2 dt := by
      apply Fin.ext; simp [fpAdd, Nat.add_comm]
    rw [hcommL, hcommR] at h3'
    have h4' := congrArg (fpSub p · dt) h3'
    rw [fpSub_add_cancel, fpSub_add_cancel] at h4'
    exact h4'
  · -- Uniqueness of (k1, k2)
    rintro ⟨k1, k2⟩ ⟨h1, h2⟩
    have hdiff : fpMul p k1 dm = dt := by
      have hsub : fpSub p (wcMac p k1 k2 m1) (wcMac p k1 k2 m2) =
                  fpSub p (fpMul p k1 m1) (fpMul p k1 m2) :=
        fpSub_add_both_right p (fpMul p k1 m1) (fpMul p k1 m2) k2
      rw [h1, h2, fpMul_sub_distrib] at hsub
      exact hsub.symm
    have hk1 : k1 = k1Star := by
      have hmul := congrArg (fpMul p · (fpInv p dm)) hdiff
      have hlhs : fpMul p (fpMul p k1 dm) (fpInv p dm) = k1 := by
        apply Fin.ext
        simp only [fpMul]
        rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod k1.val,
            fpMul_inv_right hp dm hdm_nz, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt k1.isLt]
      rw [hlhs] at hmul
      exact hmul
    subst hk1
    have hk2 : k2 = k2Star := by
      unfold wcMac at h1
      have hcomm : fpAdd p k2 (fpMul p k1Star m1) = t1 := by
        rw [← h1]; apply Fin.ext; simp [fpAdd, Nat.add_comm]
      show k2 = fpSub p t1 (fpMul p k1Star m1)
      rw [← hcomm, fpSub_add_cancel]
    rw [hk2]

/-- **Concrete Stage-1 Wegman–Carter Universality Theorem over `F_{2^61 - 1}`**:
    Zero unproven primality assumptions (`p61_prime` discharged by kernel Pocklington proof).
    Establishes unconditional forgery bound `1 / (2^61 - 1)` against ANY `P = NP` / `P = BQP` adversary. -/
theorem wcMac61_universal_unique_key (m1 m2 t1 t2 : Fin P61) (hne : m1 ≠ m2) :
    ∃ k : Fin P61 × Fin P61,
      (wcMac61 k.1 k.2 m1 = t1 ∧ wcMac61 k.1 k.2 m2 = t2) ∧
      ∀ k' : Fin P61 × Fin P61,
        (wcMac61 k'.1 k'.2 m1 = t1 ∧ wcMac61 k'.1 k'.2 m2 = t2) → k' = k :=
  wcMac_universal_unique_key P61 p61_prime m1 m2 t1 t2 hne

/-! ### Part 4: Multi-Block Horner Polynomial Wegman–Carter MAC (Matching `firmware/src/lib.rs`) -/

/-- Horner polynomial universal hash `H_{k1}(m_0, ..., m_{n-1}) mod p`,
    exact functional mirror of `wc_mac_poly` in `firmware/src/lib.rs`. -/
def wcPolyHash (p : Nat) (k1 : Fin p) (blocks : List (Fin p)) : Nat :=
  blocks.foldl (fun acc m => (((acc + m.val) % p) * k1.val) % p) 0

/-- Multi-block Wegman–Carter polynomial MAC: `tag = (H_{k1}(blocks) + k2) mod p`. -/
def wcPolyMac (p : Nat) [NeZero p] (k1 k2 : Fin p) (blocks : List (Fin p)) : Fin p :=
  ⟨(wcPolyHash p k1 blocks + k2.val) % p, Nat.mod_lt _ (neZero_pos p)⟩

/-- Exact equivalence: single-block `wcPolyMac p k1 k2 [m]` reduces identically to `wcMac p k1 k2 m`. -/
theorem wcPolyMac_single_eq_wcMac (p : Nat) [NeZero p] (k1 k2 m : Fin p) :
    wcPolyMac p k1 k2 [m] = wcMac p k1 k2 m := by
  apply Fin.ext
  simp only [wcPolyMac, wcPolyHash, wcMac, fpAdd, fpMul, List.foldl]
  rw [Nat.zero_add, Nat.mod_eq_of_lt m.isLt, Nat.mul_comm]

/-- Exact single-tag uniformity for arbitrary-length multi-block Wegman–Carter polynomial MACs. -/
theorem wcPolyMac_single_uniform (p : Nat) [NeZero p] (k1 : Fin p) (blocks : List (Fin p)) (t : Fin p) :
    ∃ k2 : Fin p, wcPolyMac p k1 k2 blocks = t ∧
      ∀ k2' : Fin p, wcPolyMac p k1 k2' blocks = t → k2' = k2 := by
  let h : Fin p := ⟨wcPolyHash p k1 blocks % p, Nat.mod_lt _ (neZero_pos p)⟩
  refine ⟨fpSub p t h, ?_, ?_⟩
  · apply Fin.ext
    simp only [wcPolyMac, fpSub, h]
    have hlt : wcPolyHash p k1 blocks % p < p := Nat.mod_lt _ (neZero_pos p)
    have hdiv : wcPolyHash p k1 blocks =
                p * (wcPolyHash p k1 blocks / p) + wcPolyHash p k1 blocks % p :=
      (Nat.div_add_mod _ p).symm
    have hp1 : p * (wcPolyHash p k1 blocks / p + 1) = p * (wcPolyHash p k1 blocks / p) + p := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.add_mod_mod]
    have hsum : wcPolyHash p k1 blocks + (t.val + (p - wcPolyHash p k1 blocks % p)) =
                t.val + p * (wcPolyHash p k1 blocks / p + 1) := by omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
  · intro k2 hk2
    have hval : (wcPolyHash p k1 blocks + k2.val) % p = t.val := congrArg Fin.val hk2
    apply Fin.ext
    simp only [fpSub, h]
    rw [← hval, Nat.mod_add_mod]
    have hdiv : wcPolyHash p k1 blocks =
                p * (wcPolyHash p k1 blocks / p) + wcPolyHash p k1 blocks % p :=
      (Nat.div_add_mod _ p).symm
    have hlt : wcPolyHash p k1 blocks % p < p := Nat.mod_lt _ (neZero_pos p)
    have hp1 : p * (wcPolyHash p k1 blocks / p + 1) = p * (wcPolyHash p k1 blocks / p) + p := by
      rw [Nat.mul_add, Nat.mul_one]
    have hsum : wcPolyHash p k1 blocks + k2.val + (p - wcPolyHash p k1 blocks % p) =
                k2.val + p * (wcPolyHash p k1 blocks / p + 1) := by omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k2.isLt]

/-! ### Part 5: General Multi-Block Wegman–Carter Polynomial Root-Count & Forgery Bounds -/

private theorem fpAdd_comm (p : Nat) [NeZero p] (a b : Fin p) :
    fpAdd p a b = fpAdd p b a := by
  apply Fin.ext
  simp [fpAdd, Nat.add_comm]

private theorem fpAdd_assoc (p : Nat) [NeZero p] (a b c : Fin p) :
    fpAdd p (fpAdd p a b) c = fpAdd p a (fpAdd p b c) := by
  apply Fin.ext
  simp only [fpAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem fpAdd_zero (p : Nat) [NeZero p] (a : Fin p) :
    fpAdd p a 0 = a := by
  apply Fin.ext
  simp [fpAdd, Nat.mod_eq_of_lt a.isLt]

private theorem fpZero_add (p : Nat) [NeZero p] (a : Fin p) :
    fpAdd p 0 a = a := by
  rw [fpAdd_comm, fpAdd_zero]

private theorem fpAdd_right_cancel (p : Nat) [NeZero p] {x y z : Fin p}
    (h : fpAdd p x z = fpAdd p y z) : x = y := by
  have h' := congrArg (fpSub p · z) h
  rwa [fpSub_add_cancel, fpSub_add_cancel] at h'

private theorem fpSub_zero (p : Nat) [NeZero p] (a : Fin p) :
    fpSub p a 0 = a := by
  apply Fin.ext
  simp only [fpSub, Fin.val_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem fpSub_self (p : Nat) [NeZero p] (a : Fin p) :
    fpSub p a a = 0 := by
  apply Fin.ext
  simp only [fpSub, Fin.val_zero]
  have ha : a.val < p := a.isLt
  have h : a.val + (p - a.val) = p := by omega
  rw [h, Nat.mod_self]

private theorem fpSub_eq_zero_iff_eq (p : Nat) [NeZero p] (a b : Fin p) :
    fpSub p a b = 0 ↔ a = b := by
  constructor
  · intro h
    exact (fpSub_eq_zero_iff p a b).mp (by rw [h]; exact Fin.val_zero p)
  · rintro rfl
    exact fpSub_self p a

private theorem fpSub_add_sub (p : Nat) [NeZero p] (a b c d : Fin p) :
    fpSub p (fpAdd p a b) (fpAdd p c d) = fpAdd p (fpSub p a c) (fpSub p b d) := by
  apply fpAdd_right_cancel p (z := fpAdd p c d)
  rw [fpAdd_sub_cancel]
  calc
    fpAdd p a b = fpAdd p (fpAdd p (fpSub p a c) c) (fpAdd p (fpSub p b d) d) := by
      rw [fpAdd_sub_cancel, fpAdd_sub_cancel]
    _ = fpAdd p (fpSub p a c) (fpAdd p c (fpAdd p (fpSub p b d) d)) := by
      rw [fpAdd_assoc]
    _ = fpAdd p (fpSub p a c) (fpAdd p (fpSub p b d) (fpAdd p c d)) := by
      congr 1
      rw [← fpAdd_assoc, fpAdd_comm p c (fpSub p b d), fpAdd_assoc]
    _ = fpAdd p (fpAdd p (fpSub p a c) (fpSub p b d)) (fpAdd p c d) := by
      rw [← fpAdd_assoc]

private theorem fpSub_add_fpSub_cancel (p : Nat) [NeZero p] (x y z : Fin p) :
    fpAdd p (fpSub p x y) (fpSub p y z) = fpSub p x z := by
  apply fpAdd_right_cancel p (z := z)
  rw [fpAdd_assoc, fpAdd_sub_cancel, fpAdd_sub_cancel, fpAdd_sub_cancel]

private theorem fpAdd_sub_rev_eq_zero (p : Nat) [NeZero p] (a b : Fin p) :
    fpAdd p (fpSub p b a) (fpSub p a b) = 0 := by
  rw [fpSub_add_fpSub_cancel, fpSub_self]

private theorem fpMul_comm (p : Nat) [NeZero p] (a b : Fin p) :
    fpMul p a b = fpMul p b a := by
  apply Fin.ext
  simp [fpMul, Nat.mul_comm]

private theorem fpMul_assoc (p : Nat) [NeZero p] (a b c : Fin p) :
    fpMul p (fpMul p a b) c = fpMul p a (fpMul p b c) := by
  apply Fin.ext
  simp only [fpMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem fpMul_zero (p : Nat) [NeZero p] (a : Fin p) :
    fpMul p a 0 = 0 := by
  apply Fin.ext
  simp [fpMul]

private theorem fpZero_mul (p : Nat) [NeZero p] (a : Fin p) :
    fpMul p 0 a = 0 := by
  rw [fpMul_comm, fpMul_zero]

private theorem fpMul_add (p : Nat) [NeZero p] (a b c : Fin p) :
    fpMul p a (fpAdd p b c) = fpAdd p (fpMul p a b) (fpMul p a c) := by
  apply Fin.ext
  simp only [fpMul, fpAdd]
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

private theorem fpSub_mul (p : Nat) [NeZero p] (a b c : Fin p) :
    fpMul p (fpSub p a b) c = fpSub p (fpMul p a c) (fpMul p b c) := by
  rw [fpMul_comm, ← fpMul_sub_distrib, fpMul_comm p c a, fpMul_comm p c b]

/-- Integral domain property modulo any prime `p` on `Nat`:
    `(a * b) % p = 0 ↔ a % p = 0 ∨ b % p = 0`. -/
theorem mul_mod_prime_eq_zero_iff {p : Nat} (hp : IsPrime p) (a b : Nat) :
    (a * b) % p = 0 ↔ a % p = 0 ∨ b % p = 0 := by
  constructor
  · intro h
    have hdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero h
    rcases isPrime_dvd_mul hp hdvd with ha | hb
    · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
    · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)
  · rintro (ha | hb)
    · rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

/-- **Prime Field Integral Domain Lemma**: over any prime field $\mathbb{F}_p$,
    a product vanishes iff one of its factors vanishes (`fpMul p a b = 0 ↔ a = 0 ∨ b = 0`). -/
theorem fpMul_eq_zero_iff {p : Nat} [NeZero p] (hp : IsPrime p) (a b : Fin p) :
    fpMul p a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have hval : (a.val * b.val) % p = 0 := by
      have := congrArg Fin.val h
      simpa [fpMul] using this
    rcases (mul_mod_prime_eq_zero_iff hp a.val b.val).mp hval with ha | hb
    · left
      apply Fin.ext
      rw [Fin.val_zero, ← Nat.mod_eq_of_lt a.isLt, ha]
    · right
      apply Fin.ext
      rw [Fin.val_zero, ← Nat.mod_eq_of_lt b.isLt, hb]
  · rintro (rfl | rfl)
    · exact fpZero_mul p b
    · exact fpMul_zero p a

/-- Ascending-order polynomial evaluation over $\mathbb{F}_p$:
    `evalPoly p [c_0, c_1, ..., c_d] x = c_0 + c_1 x + ... + c_d x^d` via Horner's rule. -/
def evalPoly (p : Nat) [NeZero p] : List (Fin p) → Fin p → Fin p
  | [], _ => 0
  | c :: cs, x => fpAdd p c (fpMul p x (evalPoly p cs x))

/-- Synthetic-division quotient `Q(x)` of `P(x) - P(r)` by `(x - r)` in ascending order. -/
def polyQuot (p : Nat) [NeZero p] (r : Fin p) : List (Fin p) → List (Fin p)
  | [] => []
  | [_] => []
  | _ :: c1 :: rest => evalPoly p (c1 :: rest) r :: polyQuot p r (c1 :: rest)

/-- Exact length of the synthetic-division quotient: `(polyQuot p r cs).length = cs.length - 1`. -/
theorem polyQuot_length (p : Nat) [NeZero p] (r : Fin p) (cs : List (Fin p)) :
    (polyQuot p r cs).length = cs.length - 1 := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | _ :: c1 :: rest =>
    simp only [polyQuot, List.length_cons]
    have ih := polyQuot_length p r (c1 :: rest)
    simp only [List.length_cons] at ih
    omega

/-- **Synthetic Division / Polynomial Remainder Identity over $\mathbb{F}_p$**:
    for ANY polynomial `cs` and ANY `r, x : Fin p`,
    `P(x) - P(r) = (x - r) * Q(x)` where `Q = polyQuot p r cs`. -/
theorem evalPoly_sub_evalPoly_eq_mul_polyQuot (p : Nat) [NeZero p]
    (cs : List (Fin p)) (r x : Fin p) :
    fpSub p (evalPoly p cs x) (evalPoly p cs r) =
      fpMul p (fpSub p x r) (evalPoly p (polyQuot p r cs) x) := by
  match cs with
  | [] =>
    simp only [evalPoly, polyQuot, fpSub_self, fpMul_zero]
  | [c0] =>
    simp only [evalPoly, polyQuot, fpMul_zero, fpAdd_zero, fpSub_self]
  | c0 :: c1 :: rest =>
    have ih := evalPoly_sub_evalPoly_eq_mul_polyQuot p (c1 :: rest) r x
    let A := evalPoly p (c1 :: rest) x
    let B := evalPoly p (c1 :: rest) r
    let Q := evalPoly p (polyQuot p r (c1 :: rest)) x
    show fpSub p (fpAdd p c0 (fpMul p x A)) (fpAdd p c0 (fpMul p r B)) =
         fpMul p (fpSub p x r) (fpAdd p B (fpMul p x Q))
    rw [fpSub_add_sub, fpSub_self, fpZero_add]
    rw [fpMul_add, fpSub_mul]
    have hterm : fpMul p (fpSub p x r) (fpMul p x Q) =
                 fpSub p (fpMul p x A) (fpMul p x B) := by
      calc
        fpMul p (fpSub p x r) (fpMul p x Q)
          = fpMul p x (fpMul p (fpSub p x r) Q) := by
            rw [← fpMul_assoc, fpMul_comm p (fpSub p x r) x, fpMul_assoc]
        _ = fpMul p x (fpSub p A B) := by
            rw [← ih]
        _ = fpSub p (fpMul p x A) (fpMul p x B) := by
            rw [← fpMul_sub_distrib]
    rw [hterm, fpAdd_comm, fpSub_add_fpSub_cancel]

private theorem evalPoly_eq_zero_of_all_zero (p : Nat) [NeZero p] (cs : List (Fin p)) (x : Fin p)
    (hz : ∀ c ∈ cs, c = 0) : evalPoly p cs x = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalPoly, hz c (List.Mem.head _),
      ih (fun d hd => hz d (List.Mem.tail _ hd)), fpMul_zero, fpAdd_zero]

private theorem polyQuot_all_zero_imp (p : Nat) [NeZero p] (r : Fin p) :
    ∀ (c0 : Fin p) (rest : List (Fin p)),
      (∀ q ∈ polyQuot p r (c0 :: rest), q = 0) →
      ∀ c ∈ rest, c = 0
  | _, [], _, _, hc => nomatch hc
  | _, c1 :: rest, hq, c, hc => by
    simp only [polyQuot] at hq
    have hhead : evalPoly p (c1 :: rest) r = 0 := hq _ (List.Mem.head _)
    have htail : ∀ q ∈ polyQuot p r (c1 :: rest), q = 0 :=
      fun q hqm => hq q (List.Mem.tail _ hqm)
    have hrest : ∀ d ∈ rest, d = 0 := polyQuot_all_zero_imp p r c1 rest htail
    have heval_rest : evalPoly p rest r = 0 := evalPoly_eq_zero_of_all_zero p rest r hrest
    have hc1 : c1 = 0 := by
      simp only [evalPoly, heval_rest, fpMul_zero, fpAdd_zero] at hhead
      exact hhead
    cases hc with
    | head => exact hc1
    | tail _ hm => exact hrest c hm

private theorem polyQuot_exists_ne_zero_of_root (p : Nat) [NeZero p]
    (cs : List (Fin p)) (r : Fin p)
    (hnz : ∃ c ∈ cs, c ≠ 0) (hroot : evalPoly p cs r = 0) :
    ∃ q ∈ polyQuot p r cs, q ≠ 0 := by
  cases cs with
  | nil =>
    rcases hnz with ⟨_, hc, _⟩
    cases hc
  | cons c0 rest =>
    exact Classical.byContradiction fun hno => by
      have hallq : ∀ q ∈ polyQuot p r (c0 :: rest), q = 0 := fun q hqm =>
        Classical.byContradiction fun hne => hno ⟨q, hqm, hne⟩
      have hrest : ∀ c ∈ rest, c = 0 := polyQuot_all_zero_imp p r c0 rest hallq
      have heval_rest : evalPoly p rest r = 0 := evalPoly_eq_zero_of_all_zero p rest r hrest
      have hc0 : c0 = 0 := by
        simp only [evalPoly, heval_rest, fpMul_zero, fpAdd_zero] at hroot
        exact hroot
      rcases hnz with ⟨c, hc, hne⟩
      cases hc with
      | head => exact hne hc0
      | tail _ hm => exact hne (hrest c hm)

/-- **Factor Theorem over $\mathbb{F}_p$**: if a nonzero polynomial `cs` vanishes at `r`,
    there exists a nonzero quotient polynomial `qs` with `qs.length + 1 = cs.length`
    (hence `qs.length < cs.length`) such that `P(x) = (x - r) * Q(x)` for all `x : Fin p`. -/
theorem evalPoly_factor_of_root (p : Nat) [NeZero p]
    (cs : List (Fin p)) (r : Fin p)
    (hnz : ∃ c ∈ cs, c ≠ 0) (hroot : evalPoly p cs r = 0) :
    ∃ qs : List (Fin p),
      qs.length + 1 = cs.length ∧
      (∃ q ∈ qs, q ≠ 0) ∧
      ∀ x : Fin p, evalPoly p cs x = fpMul p (fpSub p x r) (evalPoly p qs x) := by
  refine ⟨polyQuot p r cs, ?_, polyQuot_exists_ne_zero_of_root p cs r hnz hroot, ?_⟩
  · have hlen := polyQuot_length p r cs
    have hpos : 0 < cs.length := by
      cases cs with
      | nil => rcases hnz with ⟨_, hc, _⟩; cases hc
      | cons _ _ => exact Nat.succ_pos _
    omega
  · intro x
    have hsub := evalPoly_sub_evalPoly_eq_mul_polyQuot p cs r x
    rw [hroot, fpSub_zero] at hsub
    exact hsub

private theorem poly_roots_nodup_le_aux {p : Nat} [NeZero p] (hp : IsPrime p) :
    ∀ (n : Nat) (cs roots : List (Fin p)),
      cs.length = n →
      (∃ c ∈ cs, c ≠ 0) →
      roots.Nodup →
      (∀ r ∈ roots, evalPoly p cs r = 0) →
      roots.length ≤ n - 1
  | 0, cs, _, hlen, hnz, _, _ => by
    cases cs with
    | nil => rcases hnz with ⟨_, hc, _⟩; cases hc
    | cons _ _ => simp at hlen
  | k + 1, cs, roots, hlen, hnz, hnodup, hroots => by
    cases roots with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      have hr0 : evalPoly p cs r = 0 := hroots r (List.Mem.head _)
      rcases evalPoly_factor_of_root p cs r hnz hr0 with ⟨qs, hqlen, hqnz, hqfac⟩
      have hqk : qs.length = k := by omega
      have hqpos : 0 < qs.length := by
        cases qs with
        | nil => rcases hqnz with ⟨_, hc, _⟩; cases hc
        | cons _ _ => exact Nat.succ_pos _
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hr_not_mem, hrs_nodup⟩
      have hqroots : ∀ x ∈ rs, evalPoly p qs x = 0 := by
        intro x hxm
        have hx0 : evalPoly p cs x = 0 := hroots x (List.Mem.tail _ hxm)
        rw [hqfac x] at hx0
        rcases (fpMul_eq_zero_iff hp (fpSub p x r) (evalPoly p qs x)).mp hx0 with hxr | hqx
        · exfalso
          have heq : x = r := (fpSub_eq_zero_iff_eq p x r).mp hxr
          subst heq
          exact hr_not_mem hxm
        · exact hqx
      have ih := poly_roots_nodup_le_aux hp k qs rs hqk hqnz hrs_nodup hqroots
      simp only [List.length_cons]
      omega

/-- **Lagrange / 1D Schwartz–Zippel Root-Count Bound over $\mathbb{F}_p$**:
    over any prime field $\mathbb{F}_p$ (arbitrarily large, including `P61 = 2^61 - 1`),
    any nonzero polynomial `cs` of length `d + 1` (degree `≤ d`) has at most `d = cs.length - 1`
    distinct roots (`roots.Nodup → roots.length ≤ cs.length - 1`). -/
theorem poly_roots_nodup_le {p : Nat} [NeZero p] (hp : IsPrime p)
    (cs : List (Fin p)) (hnz : ∃ c ∈ cs, c ≠ 0)
    (roots : List (Fin p)) (hnodup : roots.Nodup)
    (hroots : ∀ r ∈ roots, evalPoly p cs r = 0) :
    roots.length ≤ cs.length - 1 :=
  poly_roots_nodup_le_aux hp cs.length cs roots rfl hnz hnodup hroots

/-- Coefficient-wise polynomial subtraction over $\mathbb{F}_p$ in ascending order. -/
def polySub (p : Nat) [NeZero p] : List (Fin p) → List (Fin p) → List (Fin p)
  | [], [] => []
  | a :: as, [] => a :: as
  | [], b :: bs => fpSub p 0 b :: polySub p [] bs
  | a :: as, b :: bs => fpSub p a b :: polySub p as bs

/-- Evaluation homomorphism for polynomial subtraction over $\mathbb{F}_p$. -/
theorem evalPoly_polySub (p : Nat) [NeZero p] (as bs : List (Fin p)) (x : Fin p) :
    evalPoly p (polySub p as bs) x = fpSub p (evalPoly p as x) (evalPoly p bs x) := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil =>
      simp only [polySub, evalPoly, fpSub_self]
    | cons b bs ihb =>
      simp only [polySub, evalPoly, ihb]
      rw [← fpMul_sub_distrib, fpMul_zero, ← fpSub_add_sub, fpAdd_zero]
  | cons a as iha =>
    cases bs with
    | nil =>
      simp only [polySub, evalPoly, fpSub_zero]
    | cons b bs =>
      simp only [polySub, evalPoly, iha bs]
      rw [← fpMul_sub_distrib, ← fpSub_add_sub]

/-- Length of a subtracted polynomial: `(polySub p as bs).length = max as.length bs.length`. -/
theorem polySub_length (p : Nat) [NeZero p] (as bs : List (Fin p)) :
    (polySub p as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [polySub]
    | cons b bs ihb =>
      simp only [polySub, List.length_cons, List.length_nil, ihb]
      omega
  | cons a as iha =>
    cases bs with
    | nil => simp [polySub]
    | cons b bs =>
      simp only [polySub, List.length_cons, iha bs]
      omega

private theorem polySub_exists_ne_zero_of_ne (p : Nat) [NeZero p] :
    ∀ (as bs : List (Fin p)), as.length = bs.length → as ≠ bs →
      ∃ c ∈ polySub p as bs, c ≠ 0
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hne => by
    by_cases hab : a = b
    · subst hab
      have hne' : as ≠ bs := fun h => hne (by rw [h])
      have hlen' : as.length = bs.length := by simpa using hlen
      rcases polySub_exists_ne_zero_of_ne p as bs hlen' hne' with ⟨c, hc, hcnz⟩
      exact ⟨c, List.Mem.tail _ hc, hcnz⟩
    · refine ⟨fpSub p a b, List.Mem.head _, ?_⟩
      intro h0
      exact hab ((fpSub_eq_zero_iff_eq p a b).mp h0)

private theorem wcPolyHash_mod_eq_evalPoly_rev (p : Nat) [NeZero p] (k1 : Fin p)
    (rev : List (Fin p)) :
    wcPolyHash p k1 rev.reverse % p = (evalPoly p (0 :: rev) k1).val := by
  induction rev with
  | nil =>
    simp only [List.reverse_nil, wcPolyHash, List.foldl, evalPoly, fpMul_zero, fpAdd_zero,
      Fin.val_zero, Nat.zero_mod]
  | cons m rs ih =>
    have hfold : wcPolyHash p k1 (rs.reverse ++ [m]) =
        (((wcPolyHash p k1 rs.reverse + m.val) % p) * k1.val) % p := by
      unfold wcPolyHash
      rw [List.foldl_append]
      rfl
    have heval : evalPoly p (0 :: m :: rs) k1 =
        fpMul p (fpAdd p (evalPoly p (0 :: rs) k1) m) k1 := by
      simp only [evalPoly, fpZero_add]
      rw [fpAdd_comm p m, fpMul_comm p k1]
    rw [List.reverse_cons, hfold, Nat.mod_mod, heval]
    simp only [fpMul, fpAdd]
    rw [← ih, Nat.mod_add_mod]

/-- Exact alignment between the Horner loop `wcPolyHash` (matching `firmware/src/lib.rs`)
    and ascending-order polynomial evaluation `evalPoly p (0 :: blocks.reverse) k1`. -/
theorem wcPolyHash_mod_eq_evalPoly (p : Nat) [NeZero p] (k1 : Fin p) (blocks : List (Fin p)) :
    wcPolyHash p k1 blocks % p = (evalPoly p (0 :: blocks.reverse) k1).val := by
  have h := wcPolyHash_mod_eq_evalPoly_rev p k1 blocks.reverse
  rwa [List.reverse_reverse] at h

/-- Exact polynomial form of the multi-block Wegman–Carter MAC:
    `wcPolyMac p k1 k2 blocks = evalPoly p (k2 :: blocks.reverse) k1`. -/
theorem wcPolyMac_eq_evalPoly (p : Nat) [NeZero p] (k1 k2 : Fin p) (blocks : List (Fin p)) :
    wcPolyMac p k1 k2 blocks = evalPoly p (k2 :: blocks.reverse) k1 := by
  apply Fin.ext
  have hhash := wcPolyHash_mod_eq_evalPoly p k1 blocks
  simp only [wcPolyMac]
  rw [← Nat.mod_add_mod, hhash]
  have h0 : evalPoly p (0 :: blocks.reverse) k1 = fpMul p k1 (evalPoly p blocks.reverse k1) := by
    simp only [evalPoly, fpZero_add]
  rw [h0]
  simp only [evalPoly, fpAdd, Nat.add_comm]

private theorem wcPolyMac_diffPoly_root (p : Nat) [NeZero p]
    (k1 k2 : Fin p) (b1 b2 : List (Fin p)) (t1 t2 : Fin p)
    (h1 : wcPolyMac p k1 k2 b1 = t1) (h2 : wcPolyMac p k1 k2 b2 = t2) :
    evalPoly p (fpSub p t2 t1 :: polySub p b1.reverse b2.reverse) k1 = 0 := by
  rw [wcPolyMac_eq_evalPoly] at h1 h2
  have hsub : fpSub p t1 t2 =
      fpMul p k1 (fpSub p (evalPoly p b1.reverse k1) (evalPoly p b2.reverse k1)) := by
    rw [← h1, ← h2]
    simp only [evalPoly]
    rw [fpSub_add_sub, fpSub_self, fpZero_add, fpMul_sub_distrib]
  simp only [evalPoly, evalPoly_polySub, ← hsub, fpAdd_sub_rev_eq_zero]

private theorem nodup_map_of_injOn {α β : Type _} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not_mem, hxs_nd⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs_nd (fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy_mem, hfy⟩
    have hxy : x = y := hinj x (List.Mem.head _) y (List.Mem.tail _ hy_mem) hfy.symm
    subst hxy
    exact hx_not_mem hy_mem

private theorem wcPolyMac_forgery_keys_le_of_diff_ne_zero (p : Nat) [NeZero p] (hp : IsPrime p)
    (b1 b2 : List (Fin p)) (t1 t2 : Fin p)
    (hnz : ∃ c ∈ polySub p b1.reverse b2.reverse, c ≠ 0)
    (kps : List (Fin p × Fin p)) (hnodup : kps.Nodup)
    (hmatch : ∀ kp ∈ kps, wcPolyMac p kp.1 kp.2 b1 = t1 ∧ wcPolyMac p kp.1 kp.2 b2 = t2) :
    kps.length ≤ max b1.length b2.length := by
  let diffPoly : List (Fin p) := fpSub p t2 t1 :: polySub p b1.reverse b2.reverse
  have hdiff_nz : ∃ c ∈ diffPoly, c ≠ 0 := by
    rcases hnz with ⟨c, hc, hcnz⟩
    exact ⟨c, List.Mem.tail _ hc, hcnz⟩
  have hfst_nd : (kps.map Prod.fst).Nodup := by
    apply nodup_map_of_injOn hnodup
    rintro ⟨k1, k2⟩ ha ⟨k1', k2'⟩ hb hfst
    simp only at hfst
    subst hfst
    have h1a := (hmatch (k1, k2) ha).1
    have h1b := (hmatch (k1, k2') hb).1
    rcases wcPolyMac_single_uniform p k1 b1 t1 with ⟨k2Star, _, huniq⟩
    have hk2 : k2 = k2Star := huniq k2 h1a
    have hk2' : k2' = k2Star := huniq k2' h1b
    rw [hk2, hk2']
  have hroots : ∀ k1 ∈ kps.map Prod.fst, evalPoly p diffPoly k1 = 0 := by
    intro k1 hk1
    rw [List.mem_map] at hk1
    rcases hk1 with ⟨⟨k1', k2'⟩, hmem, hfst⟩
    simp only at hfst
    subst hfst
    rcases hmatch (k1', k2') hmem with ⟨h1, h2⟩
    exact wcPolyMac_diffPoly_root p k1' k2' b1 b2 t1 t2 h1 h2
  have hbound := poly_roots_nodup_le hp diffPoly hdiff_nz (kps.map Prod.fst) hfst_nd hroots
  have hlen : diffPoly.length = max b1.length b2.length + 1 := by
    simp only [diffPoly, List.length_cons, polySub_length, List.length_reverse]
  rw [List.length_map, hlen] at hbound
  omega

/-- Concrete Stage-1 multi-block Wegman–Carter polynomial MAC over $\mathbb{F}_{2^{61}-1}$,
    matching `wc_mac_poly` in `firmware/src/lib.rs`. -/
def wcPolyMac61 (k1 k2 : Fin P61) (blocks : List (Fin P61)) : Fin P61 :=
  wcPolyMac P61 k1 k2 blocks

/-- **Multi-Block Wegman–Carter Polynomial Forgery Bound over $\mathbb{F}_p$**:
    For ANY prime `p`, ANY two distinct same-length messages `m1 m2 : List (Fin p)`
    (`m1.length = m2.length`, `m1 ≠ m2`), ANY target tags `t1 t2 : Fin p`, and ANY
    duplicate-free list of candidate key pairs `kps : List (Fin p × Fin p)`,
    at most `m1.length` key pairs simultaneously map `m1 ↦ t1` and `m2 ↦ t2`.
    Consequence: given a valid tag `(m1, t1)` (leaving `p` equiprobable keys by
    `wcPolyMac_single_uniform`), an unbounded `P = NP` / `P = BQP` adversary has
    forgery probability at most `m1.length / p` on any fresh same-length message `m2`. -/
theorem wcPolyMac_forgery_keys_le (p : Nat) [NeZero p] (hp : IsPrime p)
    (m1 m2 : List (Fin p)) (hlen : m1.length = m2.length) (hne : m1 ≠ m2)
    (t1 t2 : Fin p) (kps : List (Fin p × Fin p)) (hnodup : kps.Nodup)
    (hmatch : ∀ kp ∈ kps, wcPolyMac p kp.1 kp.2 m1 = t1 ∧ wcPolyMac p kp.1 kp.2 m2 = t2) :
    kps.length ≤ m1.length := by
  have hrev_len : m1.reverse.length = m2.reverse.length := by
    simp [hlen]
  have hrev_ne : m1.reverse ≠ m2.reverse := fun h => by
    apply hne
    have := congrArg List.reverse h
    simpa using this
  have hnz := polySub_exists_ne_zero_of_ne p m1.reverse m2.reverse hrev_len hrev_ne
  have hle := wcPolyMac_forgery_keys_le_of_diff_ne_zero p hp m1 m2 t1 t2 hnz kps hnodup hmatch
  omega

/-- **Concrete Stage-1 Multi-Block Wegman–Carter Forgery Bound over $\mathbb{F}_{2^{61}-1}$**:
    Discharged with zero unproven assumptions via the kernel Pocklington proof `p61_prime`.
    For any `d`-block distinct same-length messages, forgery probability is at most
    `d / (2^61 - 1)` against ANY unbounded `P = NP` or `P = BQP` adversary. -/
theorem wcPolyMac61_forgery_keys_le
    (m1 m2 : List (Fin P61)) (hlen : m1.length = m2.length) (hne : m1 ≠ m2)
    (t1 t2 : Fin P61) (kps : List (Fin P61 × Fin P61)) (hnodup : kps.Nodup)
    (hmatch : ∀ kp ∈ kps, wcPolyMac61 kp.1 kp.2 m1 = t1 ∧ wcPolyMac61 kp.1 kp.2 m2 = t2) :
    kps.length ≤ m1.length :=
  wcPolyMac_forgery_keys_le P61 p61_prime m1 m2 hlen hne t1 t2 kps hnodup hmatch

/-- Length-padded domain-separated block encoding: appends `blocks.length mod p` as the
    final block (Merkle–Damgård / GHASH length strengthening), preventing leading-zero
    collisions across messages of different lengths. -/
def wcLenPad (p : Nat) [NeZero p] (blocks : List (Fin p)) : List (Fin p) :=
  blocks ++ [⟨blocks.length % p, Nat.mod_lt _ (neZero_pos p)⟩]

/-- Length-padded domain-separated Wegman–Carter polynomial MAC over $\mathbb{F}_p$. -/
def wcPolyMacLen (p : Nat) [NeZero p] (k1 k2 : Fin p) (blocks : List (Fin p)) : Fin p :=
  wcPolyMac p k1 k2 (wcLenPad p blocks)

/-- Concrete Stage-1 length-padded Wegman–Carter polynomial MAC over $\mathbb{F}_{2^{61}-1}$. -/
def wcPolyMacLen61 (k1 k2 : Fin P61) (blocks : List (Fin P61)) : Fin P61 :=
  wcPolyMacLen P61 k1 k2 blocks

/-- Single-tag uniformity for the length-padded Wegman–Carter polynomial MAC. -/
theorem wcPolyMacLen_single_uniform (p : Nat) [NeZero p] (k1 : Fin p)
    (blocks : List (Fin p)) (t : Fin p) :
    ∃ k2 : Fin p, wcPolyMacLen p k1 k2 blocks = t ∧
      ∀ k2' : Fin p, wcPolyMacLen p k1 k2' blocks = t → k2' = k2 :=
  wcPolyMac_single_uniform p k1 (wcLenPad p blocks) t

/-- **Variable-Length Domain-Separated Wegman–Carter Forgery Bound over $\mathbb{F}_p$**:
    For ANY prime `p`, ANY two distinct messages `m1 ≠ m2 : List (Fin p)` of possibly
    DIFFERENT lengths (`m1.length < p`, `m2.length < p`), ANY tags `t1 t2 : Fin p`, and
    ANY duplicate-free list of candidate key pairs `kps : List (Fin p × Fin p)`,
    at most `max m1.length m2.length + 1` key pairs simultaneously authenticate both
    `(m1, t1)` and `(m2, t2)` under `wcPolyMacLen`. -/
theorem wcPolyMacLen_forgery_keys_le (p : Nat) [NeZero p] (hp : IsPrime p)
    (m1 m2 : List (Fin p)) (h1lt : m1.length < p) (h2lt : m2.length < p) (hne : m1 ≠ m2)
    (t1 t2 : Fin p) (kps : List (Fin p × Fin p)) (hnodup : kps.Nodup)
    (hmatch : ∀ kp ∈ kps, wcPolyMacLen p kp.1 kp.2 m1 = t1 ∧ wcPolyMacLen p kp.1 kp.2 m2 = t2) :
    kps.length ≤ max m1.length m2.length + 1 := by
  let len1 : Fin p := ⟨m1.length % p, Nat.mod_lt _ (neZero_pos p)⟩
  let len2 : Fin p := ⟨m2.length % p, Nat.mod_lt _ (neZero_pos p)⟩
  have hrev1 : (wcLenPad p m1).reverse = len1 :: m1.reverse := by
    simp [wcLenPad, len1]
  have hrev2 : (wcLenPad p m2).reverse = len2 :: m2.reverse := by
    simp [wcLenPad, len2]
  have hnz : ∃ c ∈ polySub p (wcLenPad p m1).reverse (wcLenPad p m2).reverse, c ≠ 0 := by
    rw [hrev1, hrev2]
    simp only [polySub]
    by_cases hlen : m1.length = m2.length
    · have hrev_len : m1.reverse.length = m2.reverse.length := by simp [hlen]
      have hrev_ne : m1.reverse ≠ m2.reverse := fun h => by
        apply hne
        have := congrArg List.reverse h
        simpa using this
      rcases polySub_exists_ne_zero_of_ne p m1.reverse m2.reverse hrev_len hrev_ne with ⟨c, hc, hcnz⟩
      exact ⟨c, List.Mem.tail _ hc, hcnz⟩
    · refine ⟨fpSub p len1 len2, List.Mem.head _, ?_⟩
      intro h0
      have hlen_eq : len1 = len2 := (fpSub_eq_zero_iff_eq p len1 len2).mp h0
      have hval_eq : m1.length % p = m2.length % p := congrArg Fin.val hlen_eq
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hval_eq
      exact hlen hval_eq
  have hle := wcPolyMac_forgery_keys_le_of_diff_ne_zero p hp
    (wcLenPad p m1) (wcLenPad p m2) t1 t2 hnz kps hnodup hmatch
  have hpad1 : (wcLenPad p m1).length = m1.length + 1 := by simp [wcLenPad]
  have hpad2 : (wcLenPad p m2).length = m2.length + 1 := by simp [wcLenPad]
  rw [hpad1, hpad2] at hle
  omega

/-- **Concrete Stage-1 Variable-Length Wegman–Carter Forgery Bound over $\mathbb{F}_{2^{61}-1}$**:
    Discharged with zero unproven assumptions via `p61_prime`. For ANY two distinct messages
    `m1 ≠ m2` of lengths `< 2^61 - 1`, unconditional forgery probability is at most
    `(max m1.length m2.length + 1) / (2^61 - 1)`. -/
theorem wcPolyMacLen61_forgery_keys_le
    (m1 m2 : List (Fin P61)) (h1lt : m1.length < P61) (h2lt : m2.length < P61) (hne : m1 ≠ m2)
    (t1 t2 : Fin P61) (kps : List (Fin P61 × Fin P61)) (hnodup : kps.Nodup)
    (hmatch : ∀ kp ∈ kps, wcPolyMacLen61 kp.1 kp.2 m1 = t1 ∧ wcPolyMacLen61 kp.1 kp.2 m2 = t2) :
    kps.length ≤ max m1.length m2.length + 1 :=
  wcPolyMacLen_forgery_keys_le P61 p61_prime m1 m2 h1lt h2lt hne t1 t2 kps hnodup hmatch

/-! ### Part 5: 244-Bit Independent Dual-`P61` Wegman–Carter MAC (`≤ 1.881 × 10⁻³⁷ · d²`) -/

/-- 244-bit independent dual-`P61` key (`4 × 61 = 244` bits across independent lanes A and B). -/
abbrev DualMac61Key := (Fin P61 × Fin P61) × (Fin P61 × Fin P61)

/-- 122-bit dual-`P61` authentication tag `(tagA, tagB)`. -/
abbrev DualMac61Tag := Fin P61 × Fin P61

/-- Single-block independent dual-`P61` Wegman–Carter MAC (`244`-bit key, `122`-bit tag). -/
def dualWcMac61 (k : DualMac61Key) (m : Fin P61) : DualMac61Tag :=
  (wcMac61 k.1.1 k.1.2 m, wcMac61 k.2.1 k.2.2 m)

/-- Multi-block independent dual-`P61` polynomial MAC (`244`-bit key, `122`-bit tag). -/
def dualWcPolyMac61 (k : DualMac61Key) (blocks : List (Fin P61)) : DualMac61Tag :=
  (wcPolyMac61 k.1.1 k.1.2 blocks, wcPolyMac61 k.2.1 k.2.2 blocks)

/-- Variable-length domain-separated independent dual-`P61` polynomial MAC (`244`-bit key). -/
def dualWcPolyMacLen61 (k : DualMac61Key) (blocks : List (Fin P61)) : DualMac61Tag :=
  (wcPolyMacLen61 k.1.1 k.1.2 blocks, wcPolyMacLen61 k.2.1 k.2.2 blocks)

/-- Exact numerical certificate: `1 / P61^2 < 1.881 × 10^-37` (`10^40 < 1881 * P61^2`).
    (Exact `1 / (2^61 - 1)^2 ≈ 1.880791 × 10^-37`.) -/
theorem dual_p61_forgery_bound_lt_1881e37 :
    10 ^ 40 < 1881 * (P61 * P61) := by
  decide

/-- Single-tag uniformity for the multi-block 244-bit dual-`P61` polynomial MAC:
    for ANY fixed `(k1A, k1B) : Fin P61 × Fin P61`, ANY message `blocks`, and ANY dual tag `t`,
    there exists a UNIQUE additive mask pair `(k2A, k2B) : Fin P61 × Fin P61` yielding tag `t`.
    Hence conditioning on `(m1, t1)` leaves exactly `P61^2` equiprobable 244-bit keys. -/
theorem dualWcPolyMac61_single_uniform (k1A k1B : Fin P61)
    (blocks : List (Fin P61)) (t : DualMac61Tag) :
    ∃ k2 : Fin P61 × Fin P61,
      dualWcPolyMac61 ((k1A, k2.1), (k1B, k2.2)) blocks = t ∧
      ∀ k2' : Fin P61 × Fin P61,
        dualWcPolyMac61 ((k1A, k2'.1), (k1B, k2'.2)) blocks = t → k2' = k2 := by
  rcases wcPolyMac_single_uniform P61 k1A blocks t.1 with ⟨k2A, hA, hAuniq⟩
  rcases wcPolyMac_single_uniform P61 k1B blocks t.2 with ⟨k2B, hB, hBuniq⟩
  refine ⟨(k2A, k2B), Prod.ext hA hB, ?_⟩
  rintro ⟨k2A', k2B'⟩ heq
  exact Prod.ext (hAuniq k2A' (congrArg Prod.fst heq)) (hBuniq k2B' (congrArg Prod.snd heq))

/-- Single-tag uniformity for the variable-length 244-bit dual-`P61` polynomial MAC. -/
theorem dualWcPolyMacLen61_single_uniform (k1A k1B : Fin P61)
    (blocks : List (Fin P61)) (t : DualMac61Tag) :
    ∃ k2 : Fin P61 × Fin P61,
      dualWcPolyMacLen61 ((k1A, k2.1), (k1B, k2.2)) blocks = t ∧
      ∀ k2' : Fin P61 × Fin P61,
        dualWcPolyMacLen61 ((k1A, k2'.1), (k1B, k2'.2)) blocks = t → k2' = k2 :=
  dualWcPolyMac61_single_uniform k1A k1B (wcLenPad P61 blocks) t

/-- Single-block 244-bit independent dual-`P61` key-uniqueness theorem:
    for ANY two distinct messages `m1 ≠ m2` and ANY dual tags `t1, t2 : DualMac61Tag`,
    there exists a UNIQUE 244-bit key `k : DualMac61Key` mapping `m1 ↦ t1` and `m2 ↦ t2`,
    giving unconditional forgery probability `1 / (2^61 - 1)^2 < 1.881 × 10^-37`. -/
theorem dualWcMac61_universal_unique_key (m1 m2 : Fin P61) (t1 t2 : DualMac61Tag) (hne : m1 ≠ m2) :
    ∃ k : DualMac61Key,
      (dualWcMac61 k m1 = t1 ∧ dualWcMac61 k m2 = t2) ∧
      ∀ k' : DualMac61Key, dualWcMac61 k' m1 = t1 ∧ dualWcMac61 k' m2 = t2 → k' = k := by
  rcases wcMac61_universal_unique_key m1 m2 t1.1 t2.1 hne with ⟨kA, ⟨hA1, hA2⟩, hAuniq⟩
  rcases wcMac61_universal_unique_key m1 m2 t1.2 t2.2 hne with ⟨kB, ⟨hB1, hB2⟩, hBuniq⟩
  refine ⟨(kA, kB), ⟨Prod.ext hA1 hB1, Prod.ext hA2 hB2⟩, ?_⟩
  rintro ⟨kA', kB'⟩ ⟨h1, h2⟩
  have hkA : kA' = kA := hAuniq kA' ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  have hkB : kB' = kB := hBuniq kB' ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
  exact Prod.ext hkA hkB

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if x ∈ rest then rest else x :: rest

private theorem mem_dedupList_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ xs : List α, x ∈ dedupList xs ↔ x ∈ xs
  | [] => by simp [dedupList]
  | y :: ys => by
    simp only [dedupList]
    split
    · rename_i hy
      rw [mem_dedupList_iff x ys]
      constructor
      · intro hx; exact List.Mem.tail y hx
      · intro hx
        cases hx with
        | head => exact (mem_dedupList_iff x ys).mp hy
        | tail _ h => exact h
    · simp only [List.mem_cons, mem_dedupList_iff x ys]

private theorem dedupList_nodup {α : Type} [DecidableEq α] :
    ∀ xs : List α, (dedupList xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [dedupList]
    split
    · exact dedupList_nodup ys
    · rename_i hny
      exact List.nodup_cons.mpr ⟨hny, dedupList_nodup ys⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have ⟨hx_not_in, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_in : x ∈ ys := hsub x (List.Mem.head xs)
    have hsub_erase : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun heq => hx_not_in (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.Mem.tail x hz))
    have hih := nodup_length_le_of_subset xs (ys.erase x) hxs_nd hsub_erase
    have herase_len : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx_in]
      have hpos : 0 < ys.length := List.length_pos_of_mem hx_in
      omega
    simp only [List.length_cons]
    omega

private theorem product_nodup_length_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (kps : List (α × β)) (hnodup : kps.Nodup) (aBound bBound : Nat)
    (ha : (dedupList (kps.map Prod.fst)).length ≤ aBound)
    (hb : (dedupList (kps.map Prod.snd)).length ≤ bBound) :
    kps.length ≤ aBound * bBound := by
  let lA := dedupList (kps.map Prod.fst)
  let lB := dedupList (kps.map Prod.snd)
  let prodList := lA.flatMap (fun a => lB.map (fun b => (a, b)))
  have hsub : ∀ p ∈ kps, p ∈ prodList := by
    rintro ⟨a, b⟩ hp
    have ha_mem : a ∈ lA := (mem_dedupList_iff a _).mpr (List.mem_map.mpr ⟨(a, b), hp, rfl⟩)
    have hb_mem : b ∈ lB := (mem_dedupList_iff b _).mpr (List.mem_map.mpr ⟨(a, b), hp, rfl⟩)
    exact List.mem_flatMap.mpr ⟨a, ha_mem, List.mem_map.mpr ⟨b, hb_mem, rfl⟩⟩
  have hlen_prod : prodList.length = lA.length * lB.length := by
    have hflat : ∀ (xs : List α) (ys : List β),
        (xs.flatMap (fun a => ys.map (fun b => (a, b)))).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
                   Nat.succ_mul, Nat.add_comm]
    exact hflat lA lB
  have hle1 := nodup_length_le_of_subset kps prodList hnodup hsub
  rw [hlen_prod] at hle1
  exact Nat.le_trans hle1 (Nat.mul_le_mul ha hb)

/-- **244-Bit Multi-Block Independent Dual-`P61` Forgery Bound**:
    For ANY two distinct same-length messages `m1 ≠ m2 : List (Fin P61)` of length `d`,
    ANY target dual tags `t1, t2 : DualMac61Tag`, and ANY duplicate-free list of candidate
    244-bit keys `kps : List DualMac61Key`, at most `d^2` keys simultaneously authenticate
    both `(m1, t1)` and `(m2, t2)` — yielding unconditional forgery probability
    `≤ d^2 / (2^61 - 1)^2 < 1.881 × 10^-37 · d^2` even against unbounded `P=NP`/`P=BQP`. -/
theorem dualWcPolyMac61_forgery_keys_le
    (m1 m2 : List (Fin P61)) (hlen : m1.length = m2.length) (hne : m1 ≠ m2)
    (t1 t2 : DualMac61Tag) (kps : List DualMac61Key) (hnodup : kps.Nodup)
    (hmatch : ∀ kp ∈ kps, dualWcPolyMac61 kp m1 = t1 ∧ dualWcPolyMac61 kp m2 = t2) :
    kps.length ≤ m1.length * m1.length := by
  have ha : (dedupList (kps.map Prod.fst)).length ≤ m1.length := by
    apply wcPolyMac61_forgery_keys_le m1 m2 hlen hne t1.1 t2.1 _ (dedupList_nodup _)
    intro kA hkA
    have hkA' := (mem_dedupList_iff kA _).mp hkA
    rcases List.mem_map.mp hkA' with ⟨kp, hkp, rfl⟩
    exact ⟨congrArg Prod.fst (hmatch kp hkp).1, congrArg Prod.fst (hmatch kp hkp).2⟩
  have hb : (dedupList (kps.map Prod.snd)).length ≤ m1.length := by
    apply wcPolyMac61_forgery_keys_le m1 m2 hlen hne t1.2 t2.2 _ (dedupList_nodup _)
    intro kB hkB
    have hkB' := (mem_dedupList_iff kB _).mp hkB
    rcases List.mem_map.mp hkB' with ⟨kp, hkp, rfl⟩
    exact ⟨congrArg Prod.snd (hmatch kp hkp).1, congrArg Prod.snd (hmatch kp hkp).2⟩
  exact product_nodup_length_le kps hnodup m1.length m1.length ha hb

/-- **244-Bit Variable-Length Domain-Separated Dual-`P61` Forgery Bound**:
    At most `(max m1.length m2.length + 1)^2` 244-bit keys simultaneously authenticate
    two distinct variable-length messages `m1 ≠ m2` (`< P61` blocks). -/
theorem dualWcPolyMacLen61_forgery_keys_le
    (m1 m2 : List (Fin P61)) (h1lt : m1.length < P61) (h2lt : m2.length < P61) (hne : m1 ≠ m2)
    (t1 t2 : DualMac61Tag) (kps : List DualMac61Key) (hnodup : kps.Nodup)
    (hmatch : ∀ kp ∈ kps, dualWcPolyMacLen61 kp m1 = t1 ∧ dualWcPolyMacLen61 kp m2 = t2) :
    kps.length ≤ (max m1.length m2.length + 1) * (max m1.length m2.length + 1) := by
  have ha : (dedupList (kps.map Prod.fst)).length ≤ max m1.length m2.length + 1 := by
    apply wcPolyMacLen61_forgery_keys_le m1 m2 h1lt h2lt hne t1.1 t2.1 _ (dedupList_nodup _)
    intro kA hkA
    have hkA' := (mem_dedupList_iff kA _).mp hkA
    rcases List.mem_map.mp hkA' with ⟨kp, hkp, rfl⟩
    exact ⟨congrArg Prod.fst (hmatch kp hkp).1, congrArg Prod.fst (hmatch kp hkp).2⟩
  have hb : (dedupList (kps.map Prod.snd)).length ≤ max m1.length m2.length + 1 := by
    apply wcPolyMacLen61_forgery_keys_le m1 m2 h1lt h2lt hne t1.2 t2.2 _ (dedupList_nodup _)
    intro kB hkB
    have hkB' := (mem_dedupList_iff kB _).mp hkB
    rcases List.mem_map.mp hkB' with ⟨kp, hkp, rfl⟩
    exact ⟨congrArg Prod.snd (hmatch kp hkp).1, congrArg Prod.snd (hmatch kp hkp).2⟩
  exact product_nodup_length_le kps hnodup _ _ ha hb

end PhysProofISA.ItsCrypto
