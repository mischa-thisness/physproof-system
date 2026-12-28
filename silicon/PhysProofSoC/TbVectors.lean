import PhysProofISA.Rv64Isa
import PhysProofISA.Stage3Isa
import PhysProofSoC.RtlIr
import PhysProofSoC.Mac61Tile
import PhysProofSoC.Mac61Seq
import PhysProofSoC.LandauerTile
import PhysProofSoC.Q411Ir

/-!
# PhysProofSoC.TbVectors — Deterministic Lean-Generated SoC Testbench Vectors (`rtl/tb_vectors.vh`)

Generates deterministic Verilog-2005 testbench vectors directly from the Lean 4 reference
definitions across all 15 modules in `silicon/rtl/physproof_soc.v` (8 IR modules + 7 hand-written
modules), combining:
1. Exhaustive sweeps for small control/bit-width spaces (`pp_popcount8` all 256 inputs,
   `pp_ct_mul_ctrl` all 64 control tuples, `pp_q411_mac_ctrl` all 16 control tuples).
2. Targeted boundary & corner cases for every module (exact Vault window edges, PMP `OFF`/`TOR`/
   `NA4`/`NAPOT`/`napot_all` + per-entry priority & lock-bit walking, Mersenne `2^61 - 1` fold
   edges & limb boundaries, signed `Q4.11` extremes, `custom-0` field bit flips).
3. Deterministic 64-bit LCG pseudo-random samples evaluated directly by Lean.
4. A full cycle-by-cycle clocked trace of `tt_um_physproof_guard` (with multi-cycle `pp_mac61_seq`).

Usage (from `silicon/`):
- `lake exe emit_tb_vectors` — writes `rtl/tb_vectors.vh`
- `lake exe emit_tb_vectors --check rtl/tb_vectors.vh` — verifies byte-for-byte parity

Zero Mathlib, zero `partial`, zero `sorry`, zero `native_decide`.
-/

namespace PhysProofSoC.TbVectors

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofSoC.RtlIr
open PhysProofSoC.Mac61Tile
open PhysProofSoC.Mac61Seq
open PhysProofSoC.LandauerTile
open PhysProofSoC.Q411Ir

/-! ### Deterministic Formatting & LCG Helpers (Total / Structurally Recursive) -/

private def hexDigit (d : Nat) : Char :=
  match d % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _  => 'F'

private def natToHexFixed (digits : Nat) (n : Nat) : String :=
  let rec go : Nat → Nat → List Char → String
    | 0, _, acc => String.ofList acc
    | k + 1, v, acc => go k (v / 16) (hexDigit (v % 16) :: acc)
  go digits n []

private def hv (w : Nat) (v : Nat) : String :=
  let d := (w + 3) / 4
  s!"{w}'h{natToHexFixed d (v % (2 ^ w))}"

private def hb (b : Bool) : String :=
  if b then "1'b1" else "1'b0"

/-- Deterministic 64-bit LCG (Knuth MMIX constants) for reproducible vector generation. -/
def lcgNext (s : BitVec 64) : BitVec 64 :=
  s * 6364136223846793005#64 + 1442695040888963407#64

/-- Generate `n` deterministic 64-bit values from `seed`. -/
def lcgStream : Nat → BitVec 64 → List (BitVec 64)
  | 0, _ => []
  | k + 1, s =>
    let s' := lcgNext s
    s' :: lcgStream k s'

/-- Generate `n` deterministic 64-bit quadruples from `seed`. -/
def lcgQuads : Nat → BitVec 64 → List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
  | 0, _ => []
  | k + 1, s =>
    let s1 := lcgNext s
    let s2 := lcgNext s1
    let s3 := lcgNext s2
    let s4 := lcgNext s3
    (s1, s2, s3, s4) :: lcgQuads k s4

/-- Generate `n` deterministic 64-bit pairs from `seed`. -/
def lcgPairs : Nat → BitVec 64 → List (BitVec 64 × BitVec 64)
  | 0, _ => []
  | k + 1, s =>
    let s1 := lcgNext s
    let s2 := lcgNext s1
    (s1, s2) :: lcgPairs k s2

/-! ### 1. `pp_vault_gate` Vectors (from `pmpVaultGateModule` IR) -/

private def emitVaultGateCase (priv : BitVec 2) (addr : BitVec 64) (isWr pmpAlw : Bool)
    (raw : BitVec 64) (zreq : Bool) : String :=
  let env : String → BitVec 128 := fun n =>
    if n = "priv_mode" then priv.zeroExtend 128
    else if n = "addr" then addr.zeroExtend 128
    else if n = "is_write" then if isWr then 1#128 else 0#128
    else if n = "pmp_allow" then if pmpAlw then 1#128 else 0#128
    else if n = "vault_raw_rdata" then raw.zeroExtend 128
    else if n = "zeroize_req" then if zreq then 1#128 else 0#128
    else 0#128
  let out := evalWires env pmpVaultGateModule.wires
  s!"        check_vault_gate({hv 2 priv.toNat}, {hv 64 addr.toNat}, {hb isWr}, {hb pmpAlw}, {hv 64 raw.toNat}, {hb zreq}, " ++
  s!"{hb (out "in_vault" != 0#128)}, {hb (out "vault_ce" != 0#128)}, {hb (out "vault_we" != 0#128)}, " ++
  s!"{hv 64 (out "vault_rdata_bus").toNat}, {hb (out "vault_zeroize_en" != 0#128)});"

def vaultGateVectors : List String :=
  let addrs : List (BitVec 64) :=
    [ 0x0000000080000FFF#64 -- just below vault
    , 0x0000000080001000#64 -- exact vault lo
    , 0x0000000080001001#64 -- vault lo + 1
    , 0x0000000080001008#64 -- vault interior
    , 0x0000000080001FFE#64 -- vault hi - 1
    , 0x0000000080001FFF#64 -- exact vault hi
    , 0x0000000080002000#64 -- just above vault
    , 0x0000000000001008#64 -- upper bit 31 clear
    , 0xFFFFFFFF80001008#64 -- upper 32 bits set
    ]
  let boundary :=
    addrs.flatMap fun a =>
      [ emitVaultGateCase 0#2 a true  true  0xDEADBEEFCAFEBABE#64 true
      , emitVaultGateCase 1#2 a true  true  0xA5A55A5A12345678#64 true
      , emitVaultGateCase 2#2 a true  true  0xF0F00F0F87654321#64 true
      , emitVaultGateCase 3#2 a true  true  0xDEADBEEFCAFEBABE#64 true
      , emitVaultGateCase 3#2 a false true  0x0123456789ABCDEF#64 false
      , emitVaultGateCase 3#2 a true  false 0xFFFFFFFFFFFFFFFF#64 true
      ]
  let rand := (lcgPairs 16 0x7A017001#64).map fun (r1, r2) =>
    let priv : BitVec 2 := (r1.extractLsb' 0 2)
    let inRange := r1.getLsbD 2
    let addr : BitVec 64 :=
      if inRange then 0x0000000080001000#64 ||| (r1 &&& 0xFFF#64)
      else r1
    emitVaultGateCase priv addr (r1.getLsbD 3) (r1.getLsbD 4) r2 (r1.getLsbD 5)
  boundary ++ rand

/-! ### 2. `pp_pmp_lock_byte` Vectors (from `pmpLockByteModule` IR) -/

private def emitLockByteCase (oldCfg newCfg : BitVec 8) : String :=
  let env : String → BitVec 128 := fun n =>
    if n = "old_cfg" then oldCfg.zeroExtend 128
    else if n = "new_cfg" then newCfg.zeroExtend 128
    else 0#128
  let out := evalWires env pmpLockByteModule.wires
  s!"        check_pmp_lock_byte({hv 8 oldCfg.toNat}, {hv 8 newCfg.toNat}, " ++
  s!"{hb (out "locked" != 0#128)}, {hv 8 (out "next_cfg").toNat});"

def pmpLockByteVectors : List String :=
  let corners : List (BitVec 8 × BitVec 8) :=
    [ (0x00#8, 0xFF#8), (0x01#8, 0x55#8), (0x02#8, 0xAA#8), (0x04#8, 0x18#8)
    , (0x08#8, 0x9D#8), (0x10#8, 0x00#8), (0x18#8, 0x9D#8), (0x20#8, 0x7F#8)
    , (0x40#8, 0x80#8), (0x7F#8, 0x00#8), (0x7F#8, 0xAA#8)
    , (0x80#8, 0x00#8), (0x80#8, 0xFF#8), (0x81#8, 0x00#8), (0x9D#8, 0x00#8)
    , (0x9B#8, 0x18#8), (0xFF#8, 0x00#8), (0xFF#8, 0x55#8)
    ]
  let rand := (lcgPairs 16 0x10C4B77E#64).map fun (a, b) =>
    (a.extractLsb' 0 8, b.extractLsb' 0 8)
  (corners ++ rand).map fun (o, n) => emitLockByteCase o n

/-! ### 3. `pp_mac61_unit` & `pp_mac61_seq` Vectors (from `Mac61Tile` + `Mac61Seq`) -/

private def mac61CoreTriples : List (BitVec 64 × BitVec 64 × BitVec 64) :=
  [ (7#64, 13#64, 42#64)
  , (0#64, 0#64, 0#64)
  , (0#64, 0x1FFFFFFFFFFFFFFF#64, 0#64)                     -- s2 == P61 -> 0
  , (1#64, 0x1FFFFFFFFFFFFFFF#64, 0#64)                     -- s2 == P61 -> 0
  , (1#64, 0x1FFFFFFFFFFFFFFE#64, 0#64)                     -- s2 == P61 - 1 -> P61 - 1
  , (1#64, 0#64, 0x1FFFFFFFFFFFFFFF#64)                     -- msg == P61 -> 0
  , (0x1FFFFFFFFFFFFFFF#64, 0#64, 1#64)                     -- k1 == P61 -> 0
  , (0x1FFFFFFFFFFFFFFE#64, 0#64, 0x1FFFFFFFFFFFFFFE#64)    -- (-1)*(-1) == 1
  , (0x1FFFFFFFFFFFFFFE#64, 0x1FFFFFFFFFFFFFFE#64, 0x1FFFFFFFFFFFFFFE#64) -- (-1)*(-1)+(-1) == 0
  , (0x1FFFFFFFFFFFFFFE#64, 0x1FFFFFFFFFFFFFFF#64, 0x1FFFFFFFFFFFFFFF#64) -- max masked
  , (1#64, 0x1000000000000000#64, 0#64)                     -- k2 bit 60 set
  , (0x1000000000000000#64, 0#64, 1#64)                     -- k1 bit 60 set
  , (1#64, 0#64, 0x1000000000000000#64)                     -- msg bit 60 set
  , (1#64, 0x1FFFFFFFFFFFFFFE#64, 0x1FFFFFFFFFFFFFFE#64)    -- s1 = 2^62 - 4, hi2 = 1
  , (0xE000000000000007#64, 0xE00000000000000D#64, 0xE00000000000002A#64) -- upper bits masked
  , (0xFFFFFFFFFFFFFFFF#64, 0xFFFFFFFFFFFFFFFF#64, 0xFFFFFFFFFFFFFFFF#64) -- all 1s -> 0
  -- Each 16-bit limb boundary individually (exercising all 4 Horner steps of pp_mac61_seq)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x0000000000000001#64)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x0000000000008000#64)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x0000000000010000#64)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x0000000080000000#64)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x0000000100000000#64)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x0000800000000000#64)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x0001000000000000#64)
  , (0x123456789ABCDEF1#64, 0x0000000000000005#64, 0x1000000000000000#64)
  , (0x1FEDCBA987654321#64, 0x1111222233334444#64, 0x123456789ABCDEF0#64)
  , (0x1FFFFFFFFFFFFFFE#64, 0x1FFFFFFFFFFFFFFE#64, 0x0000FFFF0000FFFF#64)
  , (0x1FFFFFFFFFFFFFFE#64, 0x1FFFFFFFFFFFFFFE#64, 0x1FFF0000FFFF0000#64)
  ]

def mac61UnitVectors : List String :=
  let rand := (lcgQuads 48 0x61C06101#64).map fun (k1, k2, msg, _) => (k1, k2, msg)
  (mac61CoreTriples ++ rand).flatMap fun (k1, k2, msg) =>
    let tag := hwMac61 k1 k2 msg
    let badTag := tag ^^^ 1#64
    [ s!"        check_mac61_unit({hv 64 k1.toNat}, {hv 64 k2.toNat}, {hv 64 msg.toNat}, {hv 64 tag.toNat}, {hv 64 tag.toNat}, 1'b1);"
    , s!"        check_mac61_unit({hv 64 k1.toNat}, {hv 64 k2.toNat}, {hv 64 msg.toNat}, {hv 64 badTag.toNat}, {hv 64 tag.toNat}, 1'b0);"
    ]

def mac61SeqVectors : List String :=
  let rand := (lcgQuads 32 0x5E061001#64).map fun (k1, k2, msg, _) => (k1, k2, msg)
  (mac61CoreTriples ++ rand).flatMap fun (k1, k2, msg) =>
    let r := mac61SeqRun mac61SeqReset k1 k2 msg [true, false, false, false, false, false]
    let tag := r.acc
    let badTag := tag ^^^ 1#64
    [ s!"        check_mac61_seq({hv 64 k1.toNat}, {hv 64 k2.toNat}, {hv 64 msg.toNat}, {hv 64 tag.toNat}, {hv 64 tag.toNat}, 1'b1);"
    , s!"        check_mac61_seq({hv 64 k1.toNat}, {hv 64 k2.toNat}, {hv 64 msg.toNat}, {hv 64 badTag.toNat}, {hv 64 tag.toNat}, 1'b0);"
    ]

/-! ### 4. `pp_custom0_dec` Vectors (from `custom0DecoderModule` IR) -/

private def emitCustom0Case (insn : BitVec 32) (priv : BitVec 2) : String :=
  let env : String → BitVec 128 := fun n =>
    if n = "insn" then insn.zeroExtend 128
    else if n = "priv_mode" then priv.zeroExtend 128
    else 0#128
  let out := evalWires env custom0DecoderModule.wires
  s!"        check_custom0_dec({hv 32 insn.toNat}, {hv 2 priv.toNat}, " ++
  s!"{hb (out "is_custom0" != 0#128)}, {hb (out "is_pp_mac61" != 0#128)}, " ++
  s!"{hb (out "is_pp_zeroize" != 0#128)}, {hb (out "mac61_en" != 0#128)}, " ++
  s!"{hb (out "zeroize_en" != 0#128)}, {hb (out "illegal_custom0" != 0#128)});"

def custom0Vectors : List String :=
  let baseMac : BitVec 32 := 0x5073058B#32  -- valid pp.mac61
  let baseZ   : BitVec 32 := 0x0003178B#32  -- valid pp.zeroize
  let insns : List (BitVec 32) :=
    [ baseMac
    , baseMac ||| (1#32 <<< 25) -- fmt = 1 (illegal)
    , baseMac ||| (2#32 <<< 25) -- fmt = 2 (illegal)
    , baseMac ||| (3#32 <<< 25) -- fmt = 3 (illegal)
    , baseZ
    , baseZ ||| (1#32 <<< 20)   -- rs2 bit 0 set (illegal)
    , baseZ ||| (1#32 <<< 24)   -- rs2 bit 4 set (illegal)
    , baseZ ||| (1#32 <<< 25)   -- funct7 bit 0 set (illegal)
    , baseZ ||| (1#32 <<< 31)   -- funct7 bit 6 set (illegal)
    , 0x0003278B#32             -- funct3 = 2 (illegal custom0)
    , 0x0003778B#32             -- funct3 = 7 (illegal custom0)
    , 0x0003058A#32             -- opcode bit 0 flipped (not custom0)
    , 0x00030589#32             -- opcode bit 1 flipped
    , 0x0003058F#32             -- opcode bit 2 flipped
    , 0x00030583#32             -- opcode bit 3 flipped
    , 0x0003059B#32             -- opcode bit 4 flipped
    , 0x000305AB#32             -- opcode bit 5 flipped
    , 0x000305CB#32             -- opcode bit 6 flipped
    , 0x00000013#32             -- ADDI nop
    ]
  let structured := insns.flatMap fun insn =>
    [0#2, 1#2, 2#2, 3#2].map fun p => emitCustom0Case insn p
  let rand := (lcgStream 16 0xC0570001#64).map fun r =>
    emitCustom0Case (r.extractLsb' 0 32) (r.extractLsb' 32 2)
  structured ++ rand

/-! ### 5. `pp_ct_mul_ctrl` Vectors (EXHAUSTIVE over all 64 control tuples) -/

private def emitCtMulCase (rstN opVal isMul isMac : Bool) (cyc : BitVec 2)
    (rs1 rs2 : BitVec 64) : String :=
  let env : String → BitVec 128 := fun n =>
    if n = "rst_n" then if rstN then 1#128 else 0#128
    else if n = "op_valid" then if opVal then 1#128 else 0#128
    else if n = "op_is_mul" then if isMul then 1#128 else 0#128
    else if n = "op_is_mac61" then if isMac then 1#128 else 0#128
    else if n = "cycle_cnt" then cyc.zeroExtend 128
    else if n = "rs1_val" then rs1.zeroExtend 128
    else if n = "rs2_val" then rs2.zeroExtend 128
    else 0#128
  let out := evalWires env ctMulCtrlModule.wires
  s!"        check_ct_mul_ctrl({hb rstN}, {hb opVal}, {hb isMul}, {hb isMac}, {hv 2 cyc.toNat}, " ++
  s!"{hv 64 rs1.toNat}, {hv 64 rs2.toNat}, " ++
  s!"{hb (out "mul_busy" != 0#128)}, {hb (out "mul_stall" != 0#128)}, " ++
  s!"{hb (out "mul_done" != 0#128)}, {hb (out "early_exit_en" != 0#128)}, " ++
  s!"{hv 2 (out "next_cycle_cnt").toNat});"

def ctMulCtrlVectors : List String :=
  let bools := [false, true]
  let cycs : List (BitVec 2) := [0#2, 1#2, 2#2, 3#2]
  let operands : List (BitVec 64 × BitVec 64) :=
    [ (0#64, 0#64)
    , (0xDEADBEEFCAFEBABE#64, 0x123456789ABCDEF0#64)
    ]
  bools.flatMap fun rstN =>
  bools.flatMap fun opVal =>
  bools.flatMap fun isMul =>
  bools.flatMap fun isMac =>
  cycs.flatMap fun cyc =>
  operands.map fun (r1, r2) =>
    emitCtMulCase rstN opVal isMul isMac cyc r1 r2

/-! ### 6. `pp_q411_mac_ctrl`, `pp_q411_mul16`, `pp_q411_mac_tile` Vectors -/

private def emitQ411TileCase (rstN opVal : Bool) (cyc : BitVec 2)
    (w x : BitVec 16) (acc : BitVec 64) : String :=
  let prod := mulOut w x
  let ctlEnv : String → BitVec 128 := fun n =>
    if n = "rst_n" then if rstN then 1#128 else 0#128
    else if n = "op_valid" then if opVal then 1#128 else 0#128
    else if n = "cycle_cnt" then cyc.zeroExtend 128
    else if n = "prod_in" then prod
    else if n = "acc_in" then acc.zeroExtend 128
    else 0#128
  let out := evalWires ctlEnv q411MacTileModule.wires
  let accNext := tileStep ctlEnv acc w x
  s!"        check_q411_tile({hb rstN}, {hb opVal}, {hv 2 cyc.toNat}, " ++
  s!"{hv 16 w.toNat}, {hv 16 x.toNat}, {hv 64 acc.toNat}, " ++
  s!"{hb (out "mac_busy" != 0#128)}, {hb (out "mac_stall" != 0#128)}, " ++
  s!"{hb (out "mac_done" != 0#128)}, {hb (out "early_exit_en" != 0#128)}, " ++
  s!"{hv 2 (out "next_cycle_cnt").toNat}, {hv 64 accNext.toNat});"

def q411TileVectors : List String :=
  let bools := [false, true]
  let cycs : List (BitVec 2) := [0#2, 1#2, 2#2, 3#2]
  -- Exhaustive over all 16 control tuples
  let ctlAll :=
    bools.flatMap fun rstN =>
    bools.flatMap fun opVal =>
    cycs.map fun cyc =>
      emitQ411TileCase rstN opVal cyc 0xFFFF#16 0x0001#16 0x0000000000000005#64
  -- Signed arithmetic edges across all 9 x 9 corner pairs
  let edges : List (BitVec 16) :=
    [ 0x8000#16, 0x8001#16, 0xF800#16, 0xFFFF#16, 0x0000#16
    , 0x0001#16, 0x0800#16, 0x7FFE#16, 0x7FFF#16 ]
  let edgeCases :=
    edges.flatMap fun w =>
    edges.map fun x =>
      emitQ411TileCase true true 3#2 w x 0x0000040000000000#64
  let rand := (lcgPairs 48 0x04110001#64).map fun (a, b) =>
    emitQ411TileCase true true (a.extractLsb' 32 2)
      (a.extractLsb' 0 16) (a.extractLsb' 16 16) b
  ctlAll ++ edgeCases ++ rand

/-! ### 7. `pp_popcount8` (ALL 256) & `pp_landauer_counter` Vectors -/

private def natRange (n : Nat) : List Nat :=
  let rec go : Nat → List Nat → List Nat
    | 0, acc => acc
    | k + 1, acc => go k (k :: acc)
  go n []

def popcount8Vectors : List String :=
  (natRange 256).map fun i =>
    let x := BitVec.ofNat 64 i
    let c := popcount64 x
    s!"        check_popcount8({hv 8 i}, {hv 4 c});"

private def emitLandauerCase (oldVal newVal : BitVec 64) : String :=
  let e := bitErasures oldVal newVal
  let t := bitToggles oldVal newVal
  s!"        check_landauer({hv 64 oldVal.toNat}, {hv 64 newVal.toNat}, {hv 7 e}, {hv 7 t});"

def landauerVectors : List String :=
  let corners : List (BitVec 64 × BitVec 64) :=
    [ (0#64, 0#64)
    , (0xFFFFFFFFFFFFFFFF#64, 0#64)
    , (0#64, 0xFFFFFFFFFFFFFFFF#64)
    , (0xFFFFFFFFFFFFFFFF#64, 0xFFFFFFFFFFFFFFFF#64)
    , (0x00000000000005A5#64, 0#64)
    , (0x0F0F0F0F0F0F0F0F#64, 0x0F0F0F0F0F0F0F0F#64)
    , (0xF0000000000000F0#64, 0x010000000000001F#64)
    , (0xAAAAAAAAAAAAAAAA#64, 0x5555555555555555#64)
    ]
  -- Walking single-bit falling and rising across all 64 bits
  let walkFall := (natRange 64).map fun b => (1#64 <<< b, 0#64)
  let walkRise := (natRange 64).map fun b => (0#64, 1#64 <<< b)
  let rand := lcgPairs 32 0x1A4DA0E8#64
  (corners ++ walkFall ++ walkRise ++ rand).map fun (o, n) => emitLandauerCase o n

/-! ### 8. `pp_pmp_entry` Vectors (from `PhysProofISA.Rv64.pmpEntryMatch`) -/

private def emitPmpEntryCase (cfg : BitVec 8) (prevAddr curAddr pa : BitVec 64) : String :=
  let m := pmpEntryMatch cfg prevAddr curAddr pa
  s!"        check_pmp_entry({hv 8 cfg.toNat}, {hv 64 prevAddr.toNat}, {hv 64 curAddr.toNat}, {hv 64 pa.toNat}, {hb m});"

def pmpEntryVectors : List String :=
  let offCases : List (BitVec 8 × BitVec 64 × BitVec 64 × BitVec 64) :=
    [ (0x07#8, 0x0#64, 0x200001FF#64, 0x80000000#64)
    , (0x87#8, 0x20000000#64, 0x20000400#64, 0x80000004#64)
    ]
  let torCases : List (BitVec 8 × BitVec 64 × BitVec 64 × BitVec 64) :=
    [ (0x08#8, 0x20000400#64, 0x20000800#64, 0x80000FFF#64) -- below prev<<2
    , (0x08#8, 0x20000400#64, 0x20000800#64, 0x80001000#64) -- exact prev<<2 (match)
    , (0x08#8, 0x20000400#64, 0x20000800#64, 0x80001001#64) -- prev<<2 + 1 (match)
    , (0x08#8, 0x20000400#64, 0x20000800#64, 0x80001FFF#64) -- cur<<2 - 1 (match)
    , (0x08#8, 0x20000400#64, 0x20000800#64, 0x80002000#64) -- exact cur<<2 (no match)
    , (0x08#8, 0x20000800#64, 0x20000800#64, 0x80002000#64) -- empty prev == cur
    , (0x08#8, 0x20000C00#64, 0x20000800#64, 0x80002500#64) -- inverted prev > cur
    , (0x8F#8, 0x00000000#64, 0x00000001#64, 0x00000000#64) -- [0, 4) match
    , (0x8F#8, 0x00000000#64, 0x00000001#64, 0x00000003#64) -- [0, 4) match
    , (0x8F#8, 0x00000000#64, 0x00000001#64, 0x00000004#64) -- [0, 4) outside
    ]
  let na4Cases : List (BitVec 8 × BitVec 64 × BitVec 64 × BitVec 64) :=
    [ (0x10#8, 0x0#64, 0x20000401#64, 0x80001003#64) -- -1 (no match)
    , (0x10#8, 0x0#64, 0x20000401#64, 0x80001004#64) -- +0 (match)
    , (0x10#8, 0x0#64, 0x20000401#64, 0x80001005#64) -- +1 (match)
    , (0x10#8, 0x0#64, 0x20000401#64, 0x80001006#64) -- +2 (match)
    , (0x10#8, 0x0#64, 0x20000401#64, 0x80001007#64) -- +3 (match)
    , (0x10#8, 0x0#64, 0x20000401#64, 0x80001008#64) -- +4 (no match)
    , (0x10#8, 0x0#64, 0x20000401#64, 0x8000100C#64) -- bit 3 diff (no match)
    ]
  let napotCases : List (BitVec 8 × BitVec 64 × BitVec 64 × BitVec 64) :=
    [ -- 8-byte NAPOT: cur_addr = 0x20000000 -> [0x80000000, 0x80000007]
      (0x18#8, 0x0#64, 0x20000000#64, 0x7FFFFFFF#64)
    , (0x18#8, 0x0#64, 0x20000000#64, 0x80000000#64)
    , (0x18#8, 0x0#64, 0x20000000#64, 0x80000007#64)
    , (0x18#8, 0x0#64, 0x20000000#64, 0x80000008#64)
    -- 16-byte NAPOT: cur_addr = 0x20000001 -> [0x80000000, 0x8000000F]
    , (0x18#8, 0x0#64, 0x20000001#64, 0x80000000#64)
    , (0x18#8, 0x0#64, 0x20000001#64, 0x80000008#64)
    , (0x18#8, 0x0#64, 0x20000001#64, 0x8000000F#64)
    , (0x18#8, 0x0#64, 0x20000001#64, 0x80000010#64)
    -- 4KB NAPOT: cur_addr = 0x200001FF -> [0x80000000, 0x80000FFF]
    , (0x18#8, 0x0#64, 0x200001FF#64, 0x7FFFFFFF#64)
    , (0x18#8, 0x0#64, 0x200001FF#64, 0x80000000#64)
    , (0x18#8, 0x0#64, 0x200001FF#64, 0x80000FFF#64)
    , (0x18#8, 0x0#64, 0x200001FF#64, 0x80001000#64)
    -- napot_all exact boundary + upper bits set + LSB/MSB cleared negative controls
    , (0x18#8, 0x0#64, 0x001FFFFFFFFFFFFF#64, 0x0000000000000000#64)
    , (0x18#8, 0x0#64, 0x001FFFFFFFFFFFFF#64, 0xFFFFFFFFFFFFFFFF#64)
    , (0x18#8, 0x0#64, 0xFFE0000000000000#64 ||| 0x001FFFFFFFFFFFFF#64, 0x123456789ABCDEF0#64)
    , (0x18#8, 0x0#64, 0x001FFFFFFFFFFFFE#64, 0x0000000000000000#64) -- LSB clear: NOT napot_all!
    , (0x18#8, 0x0#64, 0x001FFFFFFFFFFFFE#64, 0x007FFFFFFFFFFFF8#64) -- exact match for 8B at top
    , (0x18#8, 0x0#64, 0x000FFFFFFFFFFFFF#64, 0x0040000000000000#64) -- MSB bit 52 clear: NOT napot_all!
    , (0x18#8, 0x0#64, 0x000FFFFFFFFFFFFF#64, 0x003FFFFFFFFFFFFF#64) -- inside lower half
    ]
  let rand := (lcgQuads 32 0x909E4721#64).map fun (a, b, c, d) =>
    (a.extractLsb' 0 8, b &&& 0x003FFFFFFFFFFFFF#64, c &&& 0x003FFFFFFFFFFFFF#64, d)
  (offCases ++ torCases ++ na4Cases ++ napotCases ++ rand).map fun (cfg, prev, cur, pa) =>
    emitPmpEntryCase cfg prev cur pa

/-! ### 9. `pp_pmp_firewall` (4-entry) & `pp_pmp_firewall8` (8-entry) Vectors -/

private def lockBits4 (pmpcfg0 : BitVec 64) : BitVec 4 :=
  let b0 := if pmpcfg0.getLsbD 7  then 1#4 else 0#4
  let b1 := if pmpcfg0.getLsbD 15 then 2#4 else 0#4
  let b2 := if pmpcfg0.getLsbD 23 then 4#4 else 0#4
  let b3 := if pmpcfg0.getLsbD 31 then 8#4 else 0#4
  b0 ||| b1 ||| b2 ||| b3

private def lockBits8 (pmpcfg0 : BitVec 64) : BitVec 8 :=
  let b0 := if pmpcfg0.getLsbD 7  then 0x01#8 else 0#8
  let b1 := if pmpcfg0.getLsbD 15 then 0x02#8 else 0#8
  let b2 := if pmpcfg0.getLsbD 23 then 0x04#8 else 0#8
  let b3 := if pmpcfg0.getLsbD 31 then 0x08#8 else 0#8
  let b4 := if pmpcfg0.getLsbD 39 then 0x10#8 else 0#8
  let b5 := if pmpcfg0.getLsbD 47 then 0x20#8 else 0#8
  let b6 := if pmpcfg0.getLsbD 55 then 0x40#8 else 0#8
  let b7 := if pmpcfg0.getLsbD 63 then 0x80#8 else 0#8
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

private def emitFw4Case (priv : BitVec 2) (pmpcfg0 a0 a1 a2 a3 paddr : BitVec 64)
    (accMask : BitVec 8) : String :=
  let allow := pmpAllowRaw priv pmpcfg0 a0 a1 a2 a3 paddr accMask
  let locks := lockBits4 pmpcfg0
  s!"        check_pmp_fw4({hv 2 priv.toNat}, {hv 64 pmpcfg0.toNat}, " ++
  s!"{hv 64 a0.toNat}, {hv 64 a1.toNat}, {hv 64 a2.toNat}, {hv 64 a3.toNat}, " ++
  s!"{hv 64 paddr.toNat}, {hv 8 accMask.toNat}, {hb allow}, {hv 4 locks.toNat});"

private def putCfgByte (idx : Nat) (byte : BitVec 8) : BitVec 64 :=
  byte.zeroExtend 64 <<< (idx * 8)

def pmpFirewall4Vectors : List String :=
  -- 4 distinct 4KB NAPOT windows at 0x8000_0000, 1000, 2000, 3000
  let a0 := 0x200001FF#64
  let a1 := 0x200005FF#64
  let a2 := 0x200009FF#64
  let a3 := 0x20000DFF#64
  let addrs := [0x80000008#64, 0x80001008#64, 0x80002008#64, 0x80003008#64]
  -- Per-entry independent exercise (unlocked M bypass, locked M deny/allow, U allow/deny, S/2 deny, lock_bits)
  let perEntry := (natRange 4).flatMap fun i =>
    let pa := addrs.getD i 0x80000008#64
    let cfgUnlkR := putCfgByte i 0x19#8 -- L=0, NAPOT, R
    let cfgLockR := putCfgByte i 0x99#8 -- L=1, NAPOT, R
    let cfgLock0 := putCfgByte i 0x98#8 -- L=1, NAPOT, no perms
    [ emitFw4Case 3#2 cfgUnlkR a0 a1 a2 a3 pa 0x02#8 -- M unlocked bypass W -> allow
    , emitFw4Case 3#2 cfgLockR a0 a1 a2 a3 pa 0x01#8 -- M locked R -> allow
    , emitFw4Case 3#2 cfgLockR a0 a1 a2 a3 pa 0x02#8 -- M locked W -> deny
    , emitFw4Case 3#2 cfgLock0 a0 a1 a2 a3 pa 0x01#8 -- M locked no-perms -> deny
    , emitFw4Case 0#2 cfgUnlkR a0 a1 a2 a3 pa 0x01#8 -- U R -> allow
    , emitFw4Case 0#2 cfgUnlkR a0 a1 a2 a3 pa 0x02#8 -- U W -> deny
    , emitFw4Case 1#2 cfgUnlkR a0 a1 a2 a3 pa 0x04#8 -- S X -> deny
    , emitFw4Case 2#2 cfgUnlkR a0 a1 a2 a3 pa 0x01#8 -- priv=2 R -> allow (matches R)
    , emitFw4Case 2#2 cfgLock0 a0 a1 a2 a3 pa 0x01#8 -- priv=2 no-perms -> deny
    ]
  -- Priority override: entry i (deny) beats entry i+1 (allow) on same address
  let priority := (natRange 3).flatMap fun i =>
    let pa := 0x80000008#64
    let cfgDenyHi := putCfgByte i 0x98#8 ||| putCfgByte (i + 1) 0x9F#8
    let cfgAlwHi  := putCfgByte i 0x9F#8 ||| putCfgByte (i + 1) 0x98#8
    [ emitFw4Case 0#2 cfgDenyHi a0 a0 a0 a0 pa 0x01#8
    , emitFw4Case 0#2 cfgAlwHi  a0 a0 a0 a0 pa 0x01#8
    , emitFw4Case 3#2 cfgDenyHi a0 a0 a0 a0 pa 0x01#8
    ]
  -- TOR chaining across entries 0..3
  let torChain :=
    let cfgTor := 0x0F0F0F0F#64 -- all 4 TOR RWX
    let t0 := 0x20000400#64
    let t1 := 0x20000800#64
    let t2 := 0x20000C00#64
    let t3 := 0x20001000#64
    [ emitFw4Case 0#2 cfgTor t0 t1 t2 t3 0x00000000#64 0x01#8 -- entry 0 TOR low=0 boundary (kills prev_addr 0->1)
    , emitFw4Case 0#2 cfgTor t0 t1 t2 t3 0x80000000#64 0x01#8
    , emitFw4Case 0#2 cfgTor t0 t1 t2 t3 0x80001500#64 0x02#8
    , emitFw4Case 0#2 cfgTor t0 t1 t2 t3 0x80002500#64 0x04#8
    , emitFw4Case 0#2 cfgTor t0 t1 t2 t3 0x80003500#64 0x01#8
    , emitFw4Case 0#2 cfgTor t0 t1 t2 t3 0x80004000#64 0x01#8 -- unmatched U -> deny
    , emitFw4Case 3#2 cfgTor t0 t1 t2 t3 0x80004000#64 0x01#8 -- unmatched M -> allow
    , emitFw4Case 1#2 cfgTor t0 t1 t2 t3 0x80004000#64 0x01#8 -- unmatched S -> deny
    , emitFw4Case 2#2 cfgTor t0 t1 t2 t3 0x80004000#64 0x01#8 -- unmatched priv=2 -> deny
    ]
  -- Stage-1 kernel PMP config
  let s1Cfg := 0x000000009B9D1818#64
  let stage1 :=
    [ emitFw4Case 0#2 s1Cfg a0 a1 a2 a3 0x80001008#64 0x01#8
    , emitFw4Case 3#2 s1Cfg a0 a1 a2 a3 0x80001008#64 0x01#8
    , emitFw4Case 0#2 s1Cfg a0 a1 a2 a3 0x80002000#64 0x04#8
    , emitFw4Case 0#2 s1Cfg a0 a1 a2 a3 0x80002000#64 0x02#8
    , emitFw4Case 0#2 s1Cfg a0 a1 a2 a3 0x80003000#64 0x04#8
    , emitFw4Case 0#2 s1Cfg a0 a1 a2 a3 0x80003000#64 0x02#8
    ]
  perEntry ++ priority ++ torChain ++ stage1

private def emitFw8Case (priv : BitVec 2)
    (pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 paddr : BitVec 64)
    (accMask : BitVec 8) : String :=
  let allow := pmpAllow8Raw priv pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 paddr accMask
  let locks := lockBits8 pmpcfg0
  s!"        check_pmp_fw8({hv 2 priv.toNat}, {hv 64 pmpcfg0.toNat}, " ++
  s!"{hv 64 a0.toNat}, {hv 64 a1.toNat}, {hv 64 a2.toNat}, {hv 64 a3.toNat}, " ++
  s!"{hv 64 a4.toNat}, {hv 64 a5.toNat}, {hv 64 a6.toNat}, {hv 64 a7.toNat}, " ++
  s!"{hv 64 paddr.toNat}, {hv 8 accMask.toNat}, {hb allow}, {hv 8 locks.toNat});"

def pmpFirewall8Vectors : List String :=
  let a0 := 0x200001FF#64 -- 0x8000_0000..0FFF
  let a1 := 0x200005FF#64 -- 0x8000_1000..1FFF
  let a2 := 0x200009FF#64 -- 0x8000_2000..2FFF
  let a3 := 0x20000DFF#64 -- 0x8000_3000..3FFF
  let a4 := 0x200011FF#64 -- 0x8000_4000..4FFF
  let a5 := 0x200015FF#64 -- 0x8000_5000..5FFF
  let a6 := 0x200019FF#64 -- 0x8000_6000..6FFF
  let a7 := 0x20001DFF#64 -- 0x8000_7000..7FFF
  let addrs :=
    [ 0x80000008#64, 0x80001008#64, 0x80002008#64, 0x80003008#64
    , 0x80004008#64, 0x80005008#64, 0x80006008#64, 0x80007008#64 ]
  -- Per-entry independent exercise across all 8 entries (0..7)
  let perEntry := (natRange 8).flatMap fun i =>
    let pa := addrs.getD i 0x80000008#64
    let cfgUnlkR := putCfgByte i 0x19#8 -- L=0, NAPOT, R
    let cfgLockR := putCfgByte i 0x99#8 -- L=1, NAPOT, R
    let cfgLock0 := putCfgByte i 0x98#8 -- L=1, NAPOT, no perms
    [ emitFw8Case 3#2 cfgUnlkR a0 a1 a2 a3 a4 a5 a6 a7 pa 0x02#8 -- M unlocked bypass
    , emitFw8Case 3#2 cfgLockR a0 a1 a2 a3 a4 a5 a6 a7 pa 0x01#8 -- M locked R allow
    , emitFw8Case 3#2 cfgLockR a0 a1 a2 a3 a4 a5 a6 a7 pa 0x02#8 -- M locked W deny
    , emitFw8Case 3#2 cfgLock0 a0 a1 a2 a3 a4 a5 a6 a7 pa 0x01#8 -- M locked deny
    , emitFw8Case 0#2 cfgUnlkR a0 a1 a2 a3 a4 a5 a6 a7 pa 0x01#8 -- U R allow
    , emitFw8Case 0#2 cfgUnlkR a0 a1 a2 a3 a4 a5 a6 a7 pa 0x02#8 -- U W deny
    , emitFw8Case 1#2 cfgUnlkR a0 a1 a2 a3 a4 a5 a6 a7 pa 0x04#8 -- S X deny
    , emitFw8Case 2#2 cfgLock0 a0 a1 a2 a3 a4 a5 a6 a7 pa 0x01#8 -- priv=2 deny
    ]
  -- Priority override across all 7 adjacent pairs (i beats i+1)
  let priority := (natRange 7).flatMap fun i =>
    let pa := 0x80000008#64
    let cfgDenyHi := putCfgByte i 0x98#8 ||| putCfgByte (i + 1) 0x9F#8
    let cfgAlwHi  := putCfgByte i 0x9F#8 ||| putCfgByte (i + 1) 0x98#8
    [ emitFw8Case 0#2 cfgDenyHi a0 a0 a0 a0 a0 a0 a0 a0 pa 0x01#8
    , emitFw8Case 0#2 cfgAlwHi  a0 a0 a0 a0 a0 a0 a0 a0 pa 0x01#8
    , emitFw8Case 3#2 cfgDenyHi a0 a0 a0 a0 a0 a0 a0 a0 pa 0x01#8
    ]
  -- Unmatched default across all 4 privilege modes + Stage-3 kernel PMP
  let s3Cfg := 0x00999B9D9B9D1818#64
  let s3a6  := 0x20002FFF#64
  let s3a7  := 0x00000000#64
  let stage3AndDefault :=
    [ emitFw8Case 0#2 0x0F#64 0x10#64 a1 a2 a3 a4 a5 a6 a7 0x00000000#64 0x01#8 -- entry 0 TOR low=0 boundary (kills prev_addr 0->1)
    , emitFw8Case 0#2 0#64 a0 a1 a2 a3 a4 a5 a6 a7 0x80009000#64 0x01#8
    , emitFw8Case 1#2 0#64 a0 a1 a2 a3 a4 a5 a6 a7 0x80009000#64 0x01#8
    , emitFw8Case 2#2 0#64 a0 a1 a2 a3 a4 a5 a6 a7 0x80009000#64 0x01#8
    , emitFw8Case 3#2 0#64 a0 a1 a2 a3 a4 a5 a6 a7 0x80009000#64 0x01#8
    , emitFw8Case 0#2 s3Cfg a0 a1 a2 a3 a4 a5 s3a6 s3a7 0x80004000#64 0x04#8
    , emitFw8Case 0#2 s3Cfg a0 a1 a2 a3 a4 a5 s3a6 s3a7 0x80004000#64 0x02#8
    , emitFw8Case 0#2 s3Cfg a0 a1 a2 a3 a4 a5 s3a6 s3a7 0x80005000#64 0x02#8
    , emitFw8Case 0#2 s3Cfg a0 a1 a2 a3 a4 a5 s3a6 s3a7 0x80005000#64 0x04#8
    , emitFw8Case 1#2 s3Cfg a0 a1 a2 a3 a4 a5 s3a6 s3a7 0x8000B000#64 0x01#8
    , emitFw8Case 1#2 s3Cfg a0 a1 a2 a3 a4 a5 s3a6 s3a7 0x8000B000#64 0x02#8
    , emitFw8Case 1#2 s3Cfg a0 a1 a2 a3 a4 a5 s3a6 s3a7 0x80001000#64 0x01#8
    ]
  perEntry ++ priority ++ stage3AndDefault

/-! ### 10. Clocked `tt_um_physproof_guard` Cycle-by-Cycle Trace (Lean Model) -/

/-- Exact cycle-accurate Lean state of `tt_um_physproof_guard` with multi-cycle `pp_mac61_seq`. -/
structure TtGuardState where
  pmpCfg      : BitVec 8
  k1          : BitVec 64
  k2          : BitVec 64
  msg         : BitVec 64
  macStartReg : Bool
  mac         : Mac61SeqState
  deriving DecidableEq, Repr

def ttGuardReset : TtGuardState :=
  { pmpCfg      := 0x00#8
  , k1          := 7#64
  , k2          := 13#64
  , msg         := 42#64
  , macStartReg := true
  , mac         := mac61SeqReset
  }

/-- Combinational outputs `(uo_out, uio_out)` of `tt_um_physproof_guard` for a given state and pins. -/
def ttGuardOutputs (s : TtGuardState) (ui uio : BitVec 8) : BitVec 8 × BitVec 8 :=
  let lockEnv : String → BitVec 128 := fun n =>
    if n = "old_cfg" then s.pmpCfg.zeroExtend 128
    else if n = "new_cfg" then ui.zeroExtend 128
    else 0#128
  let lockOut := evalWires lockEnv pmpLockByteModule.wires
  let pmpLocked : Bool := lockOut "locked" != 0#128
  let addr : BitVec 64 :=
    0x0000000080000008#64 ||| ((uio.extractLsb' 2 4).zeroExtend 64 <<< 12)
  let vEnv : String → BitVec 128 := fun n =>
    if n = "priv_mode" then (uio.extractLsb' 0 2).zeroExtend 128
    else if n = "addr" then addr.zeroExtend 128
    else if n = "is_write" then if uio.getLsbD 6 then 1#128 else 0#128
    else if n = "pmp_allow" then if uio.getLsbD 7 then 1#128 else 0#128
    else if n = "vault_raw_rdata" then (0xA5A55A5ADEADBEEF#64).zeroExtend 128
    else if n = "zeroize_req" then if ui.getLsbD 7 then 1#128 else 0#128
    else 0#128
  let vOut := evalWires vEnv pmpVaultGateModule.wires
  let inVault   := vOut "in_vault" != 0#128
  let vaultCe   := vOut "vault_ce" != 0#128
  let vaultWe   := vOut "vault_we" != 0#128
  let zeroizeEn := vOut "vault_zeroize_en" != 0#128
  let macOk     := mac61SeqVerifyOk s.mac 307#64
  let tagLo2    : BitVec 8 := (s.mac.acc &&& 3#64).setWidth 8
  let uo : BitVec 8 :=
    (if zeroizeEn then 0x80#8 else 0#8) |||
    (if vaultWe   then 0x40#8 else 0#8) |||
    (if vaultCe   then 0x20#8 else 0#8) |||
    (if inVault   then 0x10#8 else 0#8) |||
    (if pmpLocked then 0x08#8 else 0#8) |||
    (if macOk     then 0x04#8 else 0#8) |||
    tagLo2
  let uioOut : BitVec 8 := (vOut "vault_rdata_bus").setWidth 8
  (uo, uioOut)

/-- Single rising clock edge of `tt_um_physproof_guard` (`rst_n = 1`). -/
def ttGuardClock (s : TtGuardState) (ena : Bool) (ui uio : BitVec 8) : TtGuardState :=
  let lockEnv : String → BitVec 128 := fun n =>
    if n = "old_cfg" then s.pmpCfg.zeroExtend 128
    else if n = "new_cfg" then ui.zeroExtend 128
    else 0#128
  let pmpNext : BitVec 8 := (evalWires lockEnv pmpLockByteModule.wires "next_cfg").setWidth 8
  let macStart := s.macStartReg && ena
  let mac' := mac61SeqStep s.mac macStart s.k1 s.k2 s.msg
  if !ena then
    { s with mac := mac' }
  else
    let mode := uio.extractLsb' 6 2
    if mode == 3#2 then
      { s with pmpCfg := pmpNext, macStartReg := false, mac := mac' }
    else if mode == 0#2 then
      let msg' := (s.msg <<< 8) ||| ui.zeroExtend 64
      { s with msg := msg', macStartReg := true, mac := mac' }
    else
      { s with macStartReg := false, mac := mac' }

private inductive TtOp where
  | reset (ui uio : BitVec 8) (ena : Bool)
  | comb  (ui uio : BitVec 8) (ena : Bool)
  | clock (ui uio : BitVec 8) (ena : Bool)

private def runTtScript (s : TtGuardState) : List TtOp → List String
  | [] => []
  | .reset ui uio ena :: rest =>
    let s' := ttGuardReset
    let (uo, uioOut) := ttGuardOutputs s' ui uio
    (s!"        check_tt_reset({hv 8 ui.toNat}, {hv 8 uio.toNat}, {hb ena}, {hv 8 uo.toNat}, {hv 8 uioOut.toNat});") ::
      runTtScript s' rest
  | .comb ui uio ena :: rest =>
    let (uo, uioOut) := ttGuardOutputs s ui uio
    (s!"        check_tt_comb({hv 8 ui.toNat}, {hv 8 uio.toNat}, {hb ena}, {hv 8 uo.toNat}, {hv 8 uioOut.toNat});") ::
      runTtScript s rest
  | .clock ui uio ena :: rest =>
    let s' := ttGuardClock s ena ui uio
    let (uo, uioOut) := ttGuardOutputs s' ui uio
    (s!"        check_tt_clock({hv 8 ui.toNat}, {hv 8 uio.toNat}, {hb ena}, {hv 8 uo.toNat}, {hv 8 uioOut.toNat});") ::
      runTtScript s' rest

private def shiftMsgAndRunOps (msg : BitVec 64) (idleUio : BitVec 8 := 0x80#8) : List TtOp :=
  let bytes : List (BitVec 8) :=
    [ msg.extractLsb' 56 8, msg.extractLsb' 48 8, msg.extractLsb' 40 8, msg.extractLsb' 32 8
    , msg.extractLsb' 24 8, msg.extractLsb' 16 8, msg.extractLsb' 8  8, msg.extractLsb' 0  8 ]
  (bytes.map fun b => .clock b 0x00#8 true) ++
  [ .clock 0x00#8 idleUio true -- clock 0: start=1 -> step 1
  , .clock 0x00#8 idleUio true -- clock 1: step 2
  , .clock 0x00#8 idleUio true -- clock 2: step 3
  , .clock 0x00#8 idleUio true -- clock 3: step 4
  , .clock 0x00#8 idleUio true -- clock 4: step 5
  , .clock 0x00#8 idleUio true -- clock 5: step 0, done=1, tag_out ready
  ]

def ttGuardVectors : List String :=
  let resetAndFirstMac : List TtOp :=
    [ .reset 0x00#8 0x00#8 true
    -- 6 clocks using uio_in[7:6]=2'b10 (hold msg_reg=42, run pp_mac61_seq to 307!)
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    -- Extra idle clock: verify tag_out=307 and mac_ok=1 hold
    , .clock 0x00#8 0x40#8 true
    -- Combinational Vault gate checks while MAC holds 307 (mac_ok=1, tag[1:0]=2'b11)
    , .comb  0x80#8 0xC7#8 true -- M-mode write + zeroize inside vault (0x8000_1008) -> uio_out=0xEF
    , .comb  0x80#8 0x87#8 true -- M-mode read inside vault -> uio_out=0xEF
    , .comb  0x80#8 0xC4#8 true -- U-mode write inside vault -> blocked, uio_out=0x00
    , .comb  0x80#8 0xC5#8 true -- S-mode write inside vault -> blocked, uio_out=0x00
    , .comb  0x80#8 0xC6#8 true -- reserved priv=2 -> blocked, uio_out=0x00
    , .comb  0x80#8 0x47#8 true -- M-mode, pmp_allow=0 -> vault_ce=0, uio_out=0x00
    , .comb  0x80#8 0xCB#8 true -- M-mode, addr=0x8000_2008 outside vault -> in_vault=0
    , .comb  0x80#8 0xC3#8 true -- M-mode, addr=0x8000_0008 outside vault -> in_vault=0
    , .comb  0x00#8 0xC7#8 true -- M-mode write, zeroize_req=0 -> vault_zeroize_en=0
    ]
  -- Shift in key corner messages + 8 seeded random 64-bit messages
  let msgList : List (BitVec 64) :=
    [ 0#64
    , 0x1FFFFFFFFFFFFFFE#64
    , 42#64 * 256#64 + 1#64
    , 42#64
    ] ++ lcgStream 8 0x77006101#64
  let msgOps := msgList.flatMap fun m => shiftMsgAndRunOps m 0x80#8
  -- Re-load msg=42, test ena=0 freeze, PMP unlocked -> locked -> blocked -> async reset
  let enaAndPmpOps : List TtOp :=
    shiftMsgAndRunOps 42#64 0x40#8 ++
    [ -- ena = 0 must freeze both msg_reg and pmp_cfg_reg
      .clock 0x01#8 0x00#8 false
    , .clock 0x9D#8 0xC0#8 false
    , .clock 0x00#8 0x80#8 false
    -- PMP byte: unlocked write 0x18, then lock 0x9D, then blocked overwrite 0x00
    , .clock 0x18#8 0xC0#8 true
    , .clock 0x9D#8 0xC0#8 true
    , .clock 0x00#8 0xC0#8 true
    -- Shift 1 byte (msg = 42*256 + 1) while PMP stays locked, run 6 clocks to verify tag change
    , .clock 0x01#8 0x00#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    , .clock 0x00#8 0x80#8 true
    -- Async reset clears lock and resets msg_reg=42, mac_start_reg=1, mac=reset
    , .reset 0x00#8 0x00#8 true
    ]
  runTtScript ttGuardReset (resetAndFirstMac ++ msgOps ++ enaAndPmpOps)

/-! ### Complete Emitted Verilog-2005 Header (`rtl/tb_vectors.vh`) -/

def emitTbVectorsVh : String :=
  let header :=
    [ "// ============================================================================="
    , "// Auto-generated by `lake exe emit_tb_vectors` (PhysProofSoC.TbVectors)."
    , "// DO NOT HAND-EDIT: edit PhysProofSoC/TbVectors.lean and re-emit."
    , "// Every expected output is computed directly from Lean 4 definitions."
    , "// ============================================================================="
    , "task run_lean_vectors;"
    , "    begin"
    ]
  let body :=
    [ "        // 1. pp_vault_gate (from RtlIr.pmpVaultGateModule)" ] ++ vaultGateVectors ++
    [ "        // 2. pp_pmp_lock_byte (from RtlIr.pmpLockByteModule)" ] ++ pmpLockByteVectors ++
    [ "        // 3. pp_mac61_unit (from Mac61Tile.hwMac61 / hwMac61Verify)" ] ++ mac61UnitVectors ++
    [ "        // 4. pp_mac61_seq (from Mac61Seq.mac61SeqRun)" ] ++ mac61SeqVectors ++
    [ "        // 5. pp_custom0_dec (from RtlIr.custom0DecoderModule)" ] ++ custom0Vectors ++
    [ "        // 6. pp_ct_mul_ctrl (exhaustive 64 control tuples from RtlIr.ctMulCtrlModule)" ] ++ ctMulCtrlVectors ++
    [ "        // 7. pp_q411_mac_tile / pp_q411_mul16 / pp_q411_mac_ctrl (from Q411Ir)" ] ++ q411TileVectors ++
    [ "        // 8. pp_popcount8 (exhaustive 256 inputs from LandauerTile.popcount64)" ] ++ popcount8Vectors ++
    [ "        // 9. pp_landauer_counter (from LandauerTile.bitErasures / bitToggles)" ] ++ landauerVectors ++
    [ "        // 10. pp_pmp_entry (from PhysProofISA.Rv64.pmpEntryMatch)" ] ++ pmpEntryVectors ++
    [ "        // 11. pp_pmp_firewall (from PhysProofISA.Rv64.pmpAllowRaw)" ] ++ pmpFirewall4Vectors ++
    [ "        // 12. pp_pmp_firewall8 (from PhysProofISA.Stage3.pmpAllow8Raw)" ] ++ pmpFirewall8Vectors ++
    [ "        // 13. tt_um_physproof_guard clocked trace (with multi-cycle pp_mac61_seq)" ] ++ ttGuardVectors
  let footer :=
    [ "    end"
    , "endtask"
    ]
  String.intercalate "\n" (header ++ body ++ footer) ++ "\n"

/-- Total number of Lean-generated testbench check calls emitted into `rtl/tb_vectors.vh`. -/
def totalVectorCount : Nat :=
  vaultGateVectors.length + pmpLockByteVectors.length + mac61UnitVectors.length +
  mac61SeqVectors.length + custom0Vectors.length + ctMulCtrlVectors.length +
  q411TileVectors.length + popcount8Vectors.length + landauerVectors.length +
  pmpEntryVectors.length + pmpFirewall4Vectors.length + pmpFirewall8Vectors.length +
  ttGuardVectors.length

/-- Kernel-checked sanity theorem: the clocked `tt_um_physproof_guard` Lean model starts
    with `mac_ok = 0, tag = 0` after reset and reaches `done = true, acc = 307, uo_out = 0x07`
    in 6 clock edges with `uio_in[7:6] = 2'b10`, and `popcount8Vectors` covers all 256 bytes. -/
theorem tb_wrapper_model_reaches_307 :
    let s0 := ttGuardReset
    let s1 := ttGuardClock s0 true 0x00#8 0x80#8
    let s2 := ttGuardClock s1 true 0x00#8 0x80#8
    let s3 := ttGuardClock s2 true 0x00#8 0x80#8
    let s4 := ttGuardClock s3 true 0x00#8 0x80#8
    let s5 := ttGuardClock s4 true 0x00#8 0x80#8
    let s6 := ttGuardClock s5 true 0x00#8 0x80#8
    (ttGuardOutputs s0 0x00#8 0x00#8).1 = 0x00#8 ∧
    s6.mac.done = true ∧ s6.mac.acc = 307#64 ∧
      (ttGuardOutputs s6 0x00#8 0x00#8).1 = 0x07#8 := by
  decide

private theorem natRange_go_length (n : Nat) (acc : List Nat) :
    (natRange.go n acc).length = n + acc.length := by
  induction n generalizing acc with
  | zero => simp [natRange.go]
  | succ k ih => simp [natRange.go, ih]; omega

private theorem natRange_length (n : Nat) : (natRange n).length = n := by
  simp [natRange, natRange_go_length]

private theorem lcgStream_length (n : Nat) (s : BitVec 64) : (lcgStream n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => simp [lcgStream, ih]

private theorem lcgPairs_length (n : Nat) (s : BitVec 64) : (lcgPairs n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => simp [lcgPairs, ih]

private theorem lcgQuads_length (n : Nat) (s : BitVec 64) : (lcgQuads n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => simp [lcgQuads, ih]

private theorem runTtScript_length (s : TtGuardState) (ops : List TtOp) :
    (runTtScript s ops).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [runTtScript, ih]

private theorem shiftMsgAndRunOps_length (m : BitVec 64) (u : BitVec 8) :
    (shiftMsgAndRunOps m u).length = 14 := by
  simp [shiftMsgAndRunOps]

theorem popcount8_vectors_exhaustive : popcount8Vectors.length = 256 := by
  simp [popcount8Vectors, natRange_length]

/-- Exact kernel-checked vector count across all 13 vector groups (`1,601` total).
    Guards against silently shortening any vector list in `TbVectors.lean`. -/
theorem totalVectorCount_eq : totalVectorCount = 1601 := by
  have h1 : vaultGateVectors.length = 70 := by
    simp [vaultGateVectors, lcgPairs_length]
  have h2 : pmpLockByteVectors.length = 34 := by
    simp [pmpLockByteVectors, lcgPairs_length]
  have h3 : mac61UnitVectors.length = 150 := by
    have hc : mac61CoreTriples.length = 27 := rfl
    simp [mac61UnitVectors, List.length_flatMap, Function.comp_def, List.map_const', hc, lcgQuads_length]
  have h4 : mac61SeqVectors.length = 118 := by
    have hc : mac61CoreTriples.length = 27 := rfl
    simp [mac61SeqVectors, List.length_flatMap, Function.comp_def, List.map_const', hc, lcgQuads_length]
  have h5 : custom0Vectors.length = 92 := by
    simp [custom0Vectors, lcgStream_length]
  have h6 : ctMulCtrlVectors.length = 128 := by
    simp [ctMulCtrlVectors]
  have h7 : q411TileVectors.length = 145 := by
    simp [q411TileVectors, lcgPairs_length]
  have h8 : popcount8Vectors.length = 256 := popcount8_vectors_exhaustive
  have h9 : landauerVectors.length = 168 := by
    simp [landauerVectors, natRange_length, lcgPairs_length]
  have h10 : pmpEntryVectors.length = 70 := by
    simp [pmpEntryVectors, lcgQuads_length]
  have h11 : pmpFirewall4Vectors.length = 60 := by
    simp [pmpFirewall4Vectors, List.length_flatMap, List.map_const', natRange_length]
  have h12 : pmpFirewall8Vectors.length = 97 := by
    simp [pmpFirewall8Vectors, List.length_flatMap, List.map_const', natRange_length]
  have h13 : ttGuardVectors.length = 213 := by
    simp [ttGuardVectors, runTtScript_length, List.length_flatMap, List.map_const',
          shiftMsgAndRunOps_length, lcgStream_length]
  unfold totalVectorCount
  omega

end PhysProofSoC.TbVectors

def main (args : List String) : IO UInt32 := do
  let content := PhysProofSoC.TbVectors.emitTbVectorsVh
  match args with
  | ["--check", path] =>
    let existing ← IO.FS.readFile ⟨path⟩
    if existing == content then
      IO.println s!"[emit_tb_vectors] PARITY OK: {path} matches Lean output ({PhysProofSoC.TbVectors.totalVectorCount} vectors, {content.length} bytes)"
      return 0
    else
      IO.eprintln s!"[emit_tb_vectors] PARITY MISMATCH: {path} differs from Lean output. Regenerate with `lake exe emit_tb_vectors {path}`."
      return 1
  | [path] =>
    IO.FS.writeFile ⟨path⟩ content
    IO.println s!"[emit_tb_vectors] Wrote {path} ({PhysProofSoC.TbVectors.totalVectorCount} vectors, {content.length} bytes)"
    return 0
  | [] =>
    let path : System.FilePath := ⟨"rtl/tb_vectors.vh"⟩
    IO.FS.writeFile path content
    IO.println s!"[emit_tb_vectors] Wrote {path} ({PhysProofSoC.TbVectors.totalVectorCount} vectors, {content.length} bytes)"
    return 0
  | _ =>
    IO.eprintln "Usage: emit_tb_vectors [OUT_PATH | --check PATH]"
    return 2
