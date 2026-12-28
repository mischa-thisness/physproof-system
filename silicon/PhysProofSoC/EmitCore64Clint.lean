import PhysProofSoC.Core64ClintPrint

/-! `lake exe emit_core64_clint` prints the Verilog of `PhysProofSoC.Core64Clint.coreClint`. The output is `rtl/pp_rv64im_clint_core.v`. -/

def main : IO Unit := IO.print PhysProofSoC.Core64Clint.verilog
