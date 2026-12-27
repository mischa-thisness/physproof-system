import PhysProofSoC.Core64IrqPrint

/-! `lake exe emit_core64_irq` prints the Verilog of `PhysProofSoC.Core64Irq.coreIrq`. The output is `rtl/pp_rv64im_irq_core.v`. -/

def main : IO Unit := IO.print PhysProofSoC.Core64Irq.verilog
