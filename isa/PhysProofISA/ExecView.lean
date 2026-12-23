import PhysProofISA.Stage3Isa
/-! One view of `stepStage3` for proofs: the execute stage as a separate function. -/
namespace PhysProofISA.Stage3Isa
open PhysProofISA.Rv64
theorem ite_false_view {α : Sort u} {a b : α} : (if false = true then a else b) = b := rfl

def s3LoadBytePhys (st : Stage3State) (pa : BitVec 64) : Option (BitVec 8) :=
  if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
    some (if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8)
  else if inDram pa then
    some (st.mem pa)
  else none

def s3StoreBytePhys (st : Stage3State) (pa : BitVec 64) (v : BitVec 8) : Option Stage3State :=
  if pa == UART0_BASE then
    some { st with uartTx := st.uartTx ++ [v] }
  else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then
    some st
  else if inDram pa then
    some { st with mem := writeByte st.mem pa v }
  else none

def s3DoLoad (st1 : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (width : Nat) (signed : Bool) : Stage3State :=
  let stw := bumpWalk st1
  match translateStage3 stw va width .read with
  | .pageFault   => trap3 stw CAUSE_LOAD_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_LOAD_FAULT va
  | .misaligned  => trap3 stw CAUSE_LOAD_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match s3LoadBytePhys stw pa with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      | none => trap3 stw CAUSE_LOAD_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        let u := readU16 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        let u := readU32 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { writeReg3 stw rd (readU64 stw.mem pa) with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | _ => trap3 stw CAUSE_LOAD_FAULT va

def s3DoStore (st1 : Stage3State) (nextPc : BitVec 64)
    (va : BitVec 64) (val : BitVec 64) (width : Nat) : Stage3State :=
  let stw := bumpWalk st1
  match translateStage3 stw va width .write with
  | .pageFault   => trap3 stw CAUSE_STORE_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_STORE_FAULT va
  | .misaligned  => trap3 stw CAUSE_STORE_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match s3StoreBytePhys stw pa (val.extractLsb' 0 8) with
      | some st2 => { st2 with pc := nextPc }
      | none     => trap3 stw CAUSE_STORE_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        { stw with mem := writeU16 stw.mem pa (val.extractLsb' 0 16), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        { stw with mem := writeU32 stw.mem pa (val.extractLsb' 0 32), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { stw with mem := writeU64 stw.mem pa val, pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | _ => trap3 stw CAUSE_STORE_FAULT va

def s3ExecBody (st stf : Stage3State) (word : BitVec 32) (ins : Stage3Instr) : Stage3State :=
  let nextPc := st.pc + 4#64
  match ins with
  | .fence => { stf with pc := nextPc }
  | .sfenceVma _ _ =>
    if stf.privMode == PRIV_U then
      trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
    else
      { stf with pc := nextPc }
  | .mul rd rs1 rs2 =>
    let val := readReg3 stf rs1 * readReg3 stf rs2
    { writeReg3 stf rd val with pc := nextPc }
  | .mulhu rd rs1 rs2 =>
    let a : Nat := (readReg3 stf rs1).toNat
    let b : Nat := (readReg3 stf rs2).toNat
    let val := BitVec.ofNat 64 ((a * b) >>> 64)
    { writeReg3 stf rd val with pc := nextPc }
  | .divu rd rs1 rs2 =>
    let a := readReg3 stf rs1
    let b := readReg3 stf rs2
    let val := if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
    { writeReg3 stf rd val with pc := nextPc }
  | .remu rd rs1 rs2 =>
    let a := readReg3 stf rs1
    let b := readReg3 stf rs2
    let val := if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat)
    { writeReg3 stf rd val with pc := nextPc }
  | .addiw rd rs1 imm12 =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 + imm12.signExtend 32
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .slliw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 <<< shamt.toNat
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .srliw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 >>> shamt.toNat
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .sraiw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := BitVec.sshiftRight a32 shamt.toNat
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .addw rd rs1 rs2 =>
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 + (readReg3 stf rs2).extractLsb' 0 32
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .subw rd rs1 rs2 =>
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 - (readReg3 stf rs2).extractLsb' 0 32
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .sllw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 <<< sh
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .srlw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 >>> sh
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .sraw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := BitVec.sshiftRight ((readReg3 stf rs1).extractLsb' 0 32) sh
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .base insn =>
    match insn with
    | .lui rd imm20 =>
      { writeReg3 stf rd ((imm20 ++ 0#12).signExtend 64) with pc := nextPc }
    | .auipc rd imm20 =>
      { writeReg3 stf rd (st.pc + (imm20 ++ 0#12).signExtend 64) with pc := nextPc }
    | .jal rd off =>
      let target := st.pc + off.signExtend 64
      if jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { writeReg3 stf rd nextPc with pc := target }
    | .jalr rd rs1 imm12 =>
      let target := (readReg3 stf rs1 + imm12.signExtend 64) &&& ~~~1#64
      if jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { writeReg3 stf rd nextPc with pc := target }
    | .beq rs1 rs2 off =>
      let take := readReg3 stf rs1 == readReg3 stf rs2
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bne rs1 rs2 off =>
      let take := readReg3 stf rs1 != readReg3 stf rs2
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .blt rs1 rs2 off =>
      let take := BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bge rs1 rs2 off =>
      let take := !BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bltu rs1 rs2 off =>
      let take := BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bgeu rs1 rs2 off =>
      let take := !BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .lb  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 true
    | .lbu rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 false
    | .lh  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 true
    | .lhu rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 false
    | .lw  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 true
    | .lwu rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 false
    | .ld  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 8 false
    | .sb rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 1
    | .sh rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 2
    | .sw rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 4
    | .sd rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 8
    | .addi rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 + imm12.signExtend 64) with pc := nextPc }
    | .slti rd rs1 imm12 =>
      let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .sltiu rd rs1 imm12 =>
      let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .xori rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 ^^^ imm12.signExtend 64) with pc := nextPc }
    | .ori rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 ||| imm12.signExtend 64) with pc := nextPc }
    | .andi rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 &&& imm12.signExtend 64) with pc := nextPc }
    | .slli rd rs1 shamt =>
      { writeReg3 stf rd (readReg3 stf rs1 <<< shamt.toNat) with pc := nextPc }
    | .srli rd rs1 shamt =>
      { writeReg3 stf rd (readReg3 stf rs1 >>> shamt.toNat) with pc := nextPc }
    | .srai rd rs1 shamt =>
      { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) shamt.toNat) with pc := nextPc }
    | .add rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 + readReg3 stf rs2) with pc := nextPc }
    | .sub rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 - readReg3 stf rs2) with pc := nextPc }
    | .sll rd rs1 rs2 =>
      let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
      { writeReg3 stf rd (readReg3 stf rs1 <<< sh) with pc := nextPc }
    | .slt rd rs1 rs2 =>
      let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .sltu rd rs1 rs2 =>
      let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .xor rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 ^^^ readReg3 stf rs2) with pc := nextPc }
    | .srl rd rs1 rs2 =>
      let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
      { writeReg3 stf rd (readReg3 stf rs1 >>> sh) with pc := nextPc }
    | .sra rd rs1 rs2 =>
      let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
      { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) sh) with pc := nextPc }
    | .or rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 ||| readReg3 stf rs2) with pc := nextPc }
    | .and rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 &&& readReg3 stf rs2) with pc := nextPc }
    | .csrrw rd rs1 csr =>
      if stf.privMode < csrMinPriv csr || csrReadOnly csr || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        let nw  := readReg3 stf rs1
        { writeCsr3 (writeReg3 stf rd old) csr nw with pc := nextPc }
    | .csrrs rd rs1 csr =>
      if stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsr3 stf csr
        let mask := readReg3 stf rs1
        let st2  := writeReg3 stf rd old
        let st3  := if rs1 != 0#5 then writeCsr3 st2 csr (old ||| mask) else st2
        { st3 with pc := nextPc }
    | .csrrc rd rs1 csr =>
      if stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsr3 stf csr
        let mask := readReg3 stf rs1
        let st2  := writeReg3 stf rd old
        let st3  := if rs1 != 0#5 then writeCsr3 st2 csr (old &&& ~~~mask) else st2
        { st3 with pc := nextPc }
    | .csrrwi rd zimm csr =>
      if stf.privMode < csrMinPriv csr || csrReadOnly csr || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        { writeCsr3 (writeReg3 stf rd old) csr (zimm.zeroExtend 64) with pc := nextPc }
    | .csrrsi rd zimm csr =>
      if stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        let st2 := writeReg3 stf rd old
        let st3 := if zimm != 0#5 then writeCsr3 st2 csr (old ||| zimm.zeroExtend 64) else st2
        { st3 with pc := nextPc }
    | .csrrci rd zimm csr =>
      if stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        let st2 := writeReg3 stf rd old
        let st3 := if zimm != 0#5 then writeCsr3 st2 csr (old &&& ~~~(zimm.zeroExtend 64)) else st2
        { st3 with pc := nextPc }
    | .ecall =>
      let cause :=
        if stf.privMode == PRIV_U then CAUSE_ECALL_U
        else if stf.privMode == PRIV_S then CAUSE_ECALL_S
        else CAUSE_ECALL_M
      trap3 stf cause 0#64
    | .ebreak =>
      trap3 stf CAUSE_BREAKPOINT 0#64
    | .wfi =>
      if stf.privMode == PRIV_U then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        { stf with halted := true, pc := nextPc }
    | .mret =>
      if stf.privMode != PRIV_M then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let mpp : BitVec 2 := stf.mstatus.extractLsb' 11 2
        { stf with privMode := mpp, mstatus := mstatusMret stf.mstatus, pc := legalEpc stf.mepc }
    | .illegal _ =>
      trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)

theorem stepStage3_eq_execBody (st stf : Stage3State) (pcPa : BitVec 64) (w : BitVec 32)
    (hCond : (st.halted || st.trapped) = false)
    (hStf : bumpWalk { st with mcycle := st.mcycle + 1 } = stf)
    (hTr : translateStage3 stf st.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hW : readU32 stf.mem pcPa = w) :
    stepStage3 st = s3ExecBody st stf w (decodeStage3 w) := by
  have hShape : stepStage3 st =
      if st.halted || st.trapped then st
      else
        match translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec with
        | .pageFault   => trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_PAGE_FAULT st.pc
        | .accessFault => trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_FAULT st.pc
        | .misaligned  => trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_MISALIGNED st.pc
        | .ok pa =>
          if !inDramRange pa 4 then trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_FAULT st.pc
          else s3ExecBody st (bumpWalk { st with mcycle := st.mcycle + 1 })
            (readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pa)
            (decodeStage3 (readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pa)) := rfl
  rw [hShape, hCond, ite_false_view, hStf, hTr]; dsimp only
  rw [hDr, Bool.not_true, ite_false_view, hW]


end PhysProofISA.Stage3Isa
