import PhysProofSoC.Core64

/-! `lake exe emit_core64` prints the Verilog of `PhysProofSoC.Core64.core`. The output is `rtl/pp_rv64im_core.v`. -/

def main : IO Unit := IO.print PhysProofSoC.Core64.verilog
