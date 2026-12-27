`timescale 1ns/1ps
// =============================================================================
// PhysProof-SoC v0.2 — Deterministic RTL Testbench (Icarus Verilog / Verilator)
// Verifies emitted Verilog-2005 modules against Lean 4 kernel theorems:
//   1. pp_vault_gate       -> vault_ce=0, vault_we=0, vault_rdata_bus=0 in U/S-mode
//   2. pp_pmp_lock_byte    -> L=1 hardware lock immutability across arbitrary writes
//   3. pp_mac61_unit       -> exact F_{2^61-1} Wegman-Carter MAC & tamper rejection
//   4. pp_landauer_counter -> exact bitErasures <= bitToggles <= 64 & zeroize popcount
//   5. pp_pmp_firewall     -> Stage-1 4-entry NAPOT W^X + Vault deny in U-mode
//   6. pp_pmp_firewall8    -> Stage-3 8-entry NAPOT W^X (Domain A/B + RO PT arena + Vault deny)
//   7. pp_custom0_dec      -> custom-0 pp.mac61 & M-mode-only pp.zeroize trap gate
//   8. tt_um_physproof_guard -> Tiny Tapeout SKY130/IHP wrapper integration
//   9. pp_ct_mul_ctrl      -> fixed 4-cycle constant-time Zkt RV64M / pp.mac61 controller
//  10. pp_q411_mac_tile    -> signed Q4.11 products and sums, with negative factors
// =============================================================================

module tb_physproof_soc;
    // 1. Vault Gate signals
    reg  [1:0]  priv_mode;
    reg  [63:0] addr;
    reg         is_write;
    reg         pmp_allow;
    reg  [63:0] vault_raw;
    reg         zeroize_req;
    wire        in_vault, vault_ce, vault_we, vault_zeroize_en;
    wire [63:0] vault_rdata_bus;

    pp_vault_gate u_vgate (
        .priv_mode(priv_mode), .addr(addr), .is_write(is_write), .pmp_allow(pmp_allow),
        .vault_raw_rdata(vault_raw), .zeroize_req(zeroize_req),
        .in_vault(in_vault), .vault_ce(vault_ce), .vault_we(vault_we),
        .vault_rdata_bus(vault_rdata_bus), .vault_zeroize_en(vault_zeroize_en)
    );

    // 2. PMP Lock Byte signals
    reg  [7:0] old_cfg, new_cfg;
    wire       pmp_locked;
    wire [7:0] next_cfg;
    pp_pmp_lock_byte u_lock (
        .old_cfg(old_cfg), .new_cfg(new_cfg), .locked(pmp_locked), .next_cfg(next_cfg)
    );

    // 3. MAC61 Unit signals
    reg  [63:0] k1, k2, msg, exp_tag;
    wire [63:0] tag_out;
    wire        verify_ok;
    pp_mac61_unit u_mac (
        .k1(k1), .k2(k2), .msg(msg), .expected_tag(exp_tag),
        .tag_out(tag_out), .verify_ok(verify_ok)
    );

    // 4. Landauer Counter signals
    reg  [63:0] old_val, new_val;
    wire [6:0]  erasure_delta, toggle_delta;
    pp_landauer_counter u_land (
        .old_val(old_val), .new_val(new_val),
        .erasure_delta(erasure_delta), .toggle_delta(toggle_delta)
    );

    // 5. PMP Firewall signals
    reg  [7:0]  acc_mask;
    wire        fw_allow;
    wire [3:0]  fw_locks;
    pp_pmp_firewall u_fw (
        .priv_mode(priv_mode),
        .pmpcfg0(64'h0000_0000_9B9D_1818),
        .pmpaddr0(64'h0000_0000_2000_01FF),
        .pmpaddr1(64'h0000_0000_2000_05FF),
        .pmpaddr2(64'h0000_0000_2000_09FF),
        .pmpaddr3(64'h0000_0000_2000_0DFF),
        .paddr(addr),
        .access_mask(acc_mask),
        .allow_out(fw_allow),
        .lock_bits(fw_locks)
    );

    // 6. Stage-3 8-Entry PMP Firewall signals
    wire        fw8_allow;
    wire [7:0]  fw8_locks;
    pp_pmp_firewall8 u_fw8 (
        .priv_mode(priv_mode),
        .pmpcfg0(64'h0099_9B9D_9B9D_1818),
        .pmpaddr0(64'h0000_0000_2000_01FF),
        .pmpaddr1(64'h0000_0000_2000_05FF),
        .pmpaddr2(64'h0000_0000_2000_09FF),
        .pmpaddr3(64'h0000_0000_2000_0DFF),
        .pmpaddr4(64'h0000_0000_2000_11FF),
        .pmpaddr5(64'h0000_0000_2000_15FF),
        .pmpaddr6(64'h0000_0000_2000_2FFF),
        .pmpaddr7(64'h0000_0000_0000_0000),
        .paddr(addr),
        .access_mask(acc_mask),
        .allow_out(fw8_allow),
        .lock_bits(fw8_locks)
    );

    // 7. Verified custom-0 (0x0B) ISA Decoder signals
    reg  [31:0] c0_insn;
    wire        c0_mac61_en, c0_zeroize_en, c0_illegal;
    pp_custom0_dec u_c0dec (
        .insn(c0_insn),
        .priv_mode(priv_mode),
        .mac61_en(c0_mac61_en),
        .zeroize_en(c0_zeroize_en),
        .illegal_custom0(c0_illegal)
    );

    // 8. Constant-Time Fixed-Latency Zkt RV64M / pp.mac61 Multiply Controller signals
    reg         ct_rst_n, ct_op_valid, ct_op_is_mul, ct_op_is_mac61;
    reg  [1:0]  ct_cycle_cnt;
    reg  [63:0] ct_rs1_val, ct_rs2_val;
    wire        ct_mul_busy, ct_mul_stall, ct_mul_done, ct_early_exit_en;
    wire [1:0]  ct_next_cycle_cnt;
    pp_ct_mul_ctrl u_ctmul (
        .rst_n(ct_rst_n),
        .op_valid(ct_op_valid),
        .op_is_mul(ct_op_is_mul),
        .op_is_mac61(ct_op_is_mac61),
        .cycle_cnt(ct_cycle_cnt),
        .rs1_val(ct_rs1_val),
        .rs2_val(ct_rs2_val),
        .mul_busy(ct_mul_busy),
        .mul_stall(ct_mul_stall),
        .mul_done(ct_mul_done),
        .early_exit_en(ct_early_exit_en),
        .next_cycle_cnt(ct_next_cycle_cnt)
    );

    // 10. Q4.11 multiply-accumulate tile signals
    reg         q_rst_n, q_op_valid;
    reg  [1:0]  q_cycle_cnt;
    reg  [15:0] q_w, q_x;
    reg  [63:0] q_acc;
    wire        q_busy, q_stall, q_done, q_early;
    wire [1:0]  q_next_cycle;
    wire [63:0] q_acc_next;
    pp_q411_mac_tile u_q411 (
        .rst_n(q_rst_n), .op_valid(q_op_valid), .cycle_cnt(q_cycle_cnt),
        .w_q411(q_w), .x_q411(q_x), .acc_in(q_acc),
        .mac_busy(q_busy), .mac_stall(q_stall), .mac_done(q_done),
        .early_exit_en(q_early), .next_cycle_cnt(q_next_cycle), .acc_next(q_acc_next)
    );

    // One step of the tile, compared with the simulator's own signed arithmetic.
    task check_q411;
        input signed [15:0] w;
        input signed [15:0] x;
        input signed [63:0] acc;
        reg signed [63:0] want;
        begin
            want = w * x;
            want = want + acc;
            q_w = w; q_x = x; q_acc = acc; #1;
            if (q_acc_next !== want) begin
                $display("FAIL Test 10: %0d * %0d + %0d gave %0d, expected %0d",
                         w, x, acc, $signed(q_acc_next), want);
                fail_count = fail_count + 1;
            end
        end
    endtask

    // 8. Tiny Tapeout wrapper signals (Test 11)
    reg  [7:0]  tt_ui, tt_uio;
    reg         tt_ena, tt_clk, tt_rst_n;
    wire [7:0]  tt_uo, tt_uio_out, tt_uio_oe;
    reg  [63:0] tt_msg;
    integer     tt_i, tt_seed;
    tt_um_physproof_guard u_tt (
        .ui_in(tt_ui), .uo_out(tt_uo), .uio_in(tt_uio), .uio_out(tt_uio_out), .uio_oe(tt_uio_oe),
        .ena(tt_ena), .clk(tt_clk), .rst_n(tt_rst_n)
    );

    // Compares the wrapper's output pins with the expected values.
    task check_tt;
        input [7:0] want_uo;
        input [7:0] want_uio;
        begin
            #1;
            if (tt_uo !== want_uo || tt_uio_out !== want_uio || tt_uio_oe !== 8'h00) begin
                $display("FAIL Test 11: ui=%h uio=%h gave uo=%b uio_out=%h oe=%h, expected uo=%b uio_out=%h",
                         tt_ui, tt_uio, tt_uo, tt_uio_out, tt_uio_oe, want_uo, want_uio);
                fail_count = fail_count + 1;
            end
        end
    endtask

    // One rising clock edge with these input pins.
    task clock_tt;
        input [7:0] ui;
        input [7:0] uio;
        begin
            tt_ui = ui; tt_uio = uio; #1;
            tt_clk = 1'b1; #1;
            tt_clk = 1'b0; #1;
        end
    endtask

    integer q_i, q_j, q_seed;
    reg signed [15:0] q_edge [0:8];
    reg signed [63:0] q_sum;

    integer fail_count;
    integer ct_cyc;
    integer ct_op_sel;
    reg        exp_ct_done;
    reg        exp_ct_stall;
    reg [1:0]  exp_ct_next;
    reg        ref_busy, ref_stall, ref_done, ref_early;
    reg [1:0]  ref_next;

    initial begin
        fail_count = 0;

        // Test 1: U-mode Vault attack MUST hold vault_ce=0, vault_we=0, vault_rdata_bus=0
        priv_mode   = 2'd0; // PRIV_U
        addr        = 64'h0000_0000_8000_1008;
        is_write    = 1'b1;
        pmp_allow   = 1'b1; // even if PMP were forced high, physical gate blocks non-M!
        vault_raw   = 64'hDEAD_BEEF_CAFE_BABE;
        zeroize_req = 1'b1;
        acc_mask    = 8'h01; // PMP_R
        #1;
        if (in_vault !== 1'b1 || vault_ce !== 1'b0 || vault_we !== 1'b0 ||
            vault_rdata_bus !== 64'd0 || vault_zeroize_en !== 1'b0 || fw_allow !== 1'b0) begin
            $display("FAIL Test 1: U-mode Vault isolation violated!");
            fail_count = fail_count + 1;
        end

        // Test 2: M-mode Vault access allowed & drives rdata_bus
        priv_mode = 2'd3; // PRIV_M
        #1;
        if (vault_ce !== 1'b1 || vault_we !== 1'b1 || vault_rdata_bus !== 64'hDEAD_BEEF_CAFE_BABE ||
            vault_zeroize_en !== 1'b1 || fw_allow !== 1'b1 || fw_locks !== 4'b1100) begin
            $display("FAIL Test 2: M-mode Vault access mismatch!");
            fail_count = fail_count + 1;
        end

        // Test 3: PMP L=1 lock byte immutability
        old_cfg = 8'h9D; new_cfg = 8'h00; #1;
        if (pmp_locked !== 1'b1 || next_cfg !== 8'h9D) begin
            $display("FAIL Test 3: Locked PMP byte modified!");
            fail_count = fail_count + 1;
        end
        old_cfg = 8'h18; new_cfg = 8'h9D; #1;
        if (pmp_locked !== 1'b0 || next_cfg !== 8'h9D) begin
            $display("FAIL Test 3b: Unlocked PMP byte failed to update!");
            fail_count = fail_count + 1;
        end

        // Test 4: F_{2^61-1} Wegman-Carter MAC exactness & tamper rejection
        k1 = 64'd7; k2 = 64'd13; msg = 64'd42; exp_tag = 64'd307; #1;
        if (tag_out !== 64'd307 || verify_ok !== 1'b1) begin
            $display("FAIL Test 4a: MAC61(7,13,42) got %0d", tag_out);
            fail_count = fail_count + 1;
        end
        // Boundary: (P61-1)*(P61-1) + 0 == (-1)*(-1) == 1 mod P61
        k1 = 64'h1FFF_FFFF_FFFF_FFFE; k2 = 64'd0; msg = 64'h1FFF_FFFF_FFFF_FFFE; exp_tag = 64'd1; #1;
        if (tag_out !== 64'd1 || verify_ok !== 1'b1) begin
            $display("FAIL Test 4b: MAC61 Mersenne boundary got %0h", tag_out);
            fail_count = fail_count + 1;
        end
        // Single-bit tamper rejection
        msg = 64'h1FFF_FFFF_FFFF_FFFF; #1;
        if (verify_ok !== 1'b0) begin
            $display("FAIL Test 4c: MAC61 failed to reject tampered message!");
            fail_count = fail_count + 1;
        end

        // Test 5: Landauer bit-erasure & toggle bounds
        old_val = 64'h0000_0000_0000_05A5; new_val = 64'd0; #1; // 0x5A5 = 0b0101_1010_0101 (6 ones)
        if (erasure_delta !== 7'd6 || toggle_delta !== 7'd6) begin
            $display("FAIL Test 5a: Landauer zeroize count got e=%0d t=%0d", erasure_delta, toggle_delta);
            fail_count = fail_count + 1;
        end
        old_val = 64'h0F0F_0F0F_0F0F_0F0F; new_val = 64'h0F0F_0F0F_0F0F_0F0F; #1;
        if (erasure_delta !== 7'd0 || toggle_delta !== 7'd0) begin
            $display("FAIL Test 5b: Idle Landauer erasure non-zero!");
            fail_count = fail_count + 1;
        end

        // 5c-5e: bits that go up as well, so erasures and toggles differ
        old_val = 64'hF000_0000_0000_00F0; new_val = 64'h0100_0000_0000_001F; #1; // 7 bits fall, 5 rise
        if (erasure_delta !== 7'd7 || toggle_delta !== 7'd12) begin
            $display("FAIL Test 5c: mixed Landauer count got e=%0d t=%0d", erasure_delta, toggle_delta);
            fail_count = fail_count + 1;
        end
        old_val = 64'd0; new_val = 64'hFFFF_FFFF_FFFF_FFFF; #1; // 64 bits rise, none falls
        if (erasure_delta !== 7'd0 || toggle_delta !== 7'd64) begin
            $display("FAIL Test 5d: rising Landauer count got e=%0d t=%0d", erasure_delta, toggle_delta);
            fail_count = fail_count + 1;
        end
        old_val = 64'hFFFF_FFFF_FFFF_FFFF; new_val = 64'd0; #1; // 64 bits fall
        if (erasure_delta !== 7'd64 || toggle_delta !== 7'd64) begin
            $display("FAIL Test 5e: full Landauer erase got e=%0d t=%0d", erasure_delta, toggle_delta);
            fail_count = fail_count + 1;
        end

        // Test 6: Stage-1 W^X in U-mode (exec U-Code OK, exec U-Data DENIED, write U-Code DENIED)
        priv_mode = 2'd0; addr = 64'h0000_0000_8000_2000; acc_mask = 8'h04; #1; // R|X U-Code exec
        if (fw_allow !== 1'b1) begin $display("FAIL Test 6a"); fail_count = fail_count + 1; end
        acc_mask = 8'h02; #1; // write U-Code -> DENY
        if (fw_allow !== 1'b0) begin $display("FAIL Test 6b"); fail_count = fail_count + 1; end
        addr = 64'h0000_0000_8000_3000; acc_mask = 8'h04; #1; // exec U-Data -> DENY
        if (fw_allow !== 1'b0) begin $display("FAIL Test 6c"); fail_count = fail_count + 1; end

        // Test 7: Stage-3 8-entry PMP firewall (Domain B W^X, RO Sv39 PT arena pmp6, Vault deny)
        priv_mode = 2'd0; addr = 64'h0000_0000_8000_4000; acc_mask = 8'h04; #1; // Dom-B U-Code X -> ALLOW
        if (fw8_allow !== 1'b1 || fw8_locks !== 8'b0111_1100) begin
            $display("FAIL Test 7a: fw8 Dom-B exec allow=%b locks=%b", fw8_allow, fw8_locks);
            fail_count = fail_count + 1;
        end
        acc_mask = 8'h02; #1; // Dom-B U-Code W -> DENY
        if (fw8_allow !== 1'b0) begin $display("FAIL Test 7b"); fail_count = fail_count + 1; end
        addr = 64'h0000_0000_8000_5000; acc_mask = 8'h02; #1; // Dom-B U-Data W -> ALLOW
        if (fw8_allow !== 1'b1) begin $display("FAIL Test 7c"); fail_count = fail_count + 1; end
        acc_mask = 8'h04; #1; // Dom-B U-Data X -> DENY
        if (fw8_allow !== 1'b0) begin $display("FAIL Test 7d"); fail_count = fail_count + 1; end
        priv_mode = 2'd1; addr = 64'h0000_0000_8000_B000; acc_mask = 8'h01; #1; // S-mode PTW R on pmp6 -> ALLOW
        if (fw8_allow !== 1'b1) begin $display("FAIL Test 7e"); fail_count = fail_count + 1; end
        acc_mask = 8'h02; #1; // S-mode W on RO PT arena pmp6 -> DENY
        if (fw8_allow !== 1'b0) begin $display("FAIL Test 7f"); fail_count = fail_count + 1; end
        addr = 64'h0000_0000_8000_1000; acc_mask = 8'h01; #1; // S-mode Vault R -> DENY
        if (fw8_allow !== 1'b0) begin $display("FAIL Test 7g"); fail_count = fail_count + 1; end

        // Test 8: Verified custom-0 (0x0B) ISA decoder (pp.mac61 + M-mode-only pp.zeroize)
        // pp.mac61 a1(11), t1(6), t2(7), a0(10): {5'd10, 2'b00, 5'd7, 5'd6, 3'b000, 5'd11, 7'h0B} = 32'h5073_058B
        priv_mode = 2'd0; c0_insn = 32'h5073_058B; #1;
        if (c0_mac61_en !== 1'b1 || c0_zeroize_en !== 1'b0 || c0_illegal !== 1'b0) begin
            $display("FAIL Test 8a: pp.mac61 decode failed");
            fail_count = fail_count + 1;
        end
        // pp.zeroize a5(15), t1(6): {7'd0, 5'd0, 5'd6, 3'b001, 5'd15, 7'h0B} = 32'h0003_178B
        priv_mode = 2'd0; c0_insn = 32'h0003_178B; #1; // U-mode MUST trap!
        if (c0_mac61_en !== 1'b0 || c0_zeroize_en !== 1'b0 || c0_illegal !== 1'b1) begin
            $display("FAIL Test 8b: U-mode pp.zeroize did not trap!");
            fail_count = fail_count + 1;
        end
        priv_mode = 2'd1; #1; // S-mode MUST trap!
        if (c0_zeroize_en !== 1'b0 || c0_illegal !== 1'b1) begin
            $display("FAIL Test 8c: S-mode pp.zeroize did not trap!");
            fail_count = fail_count + 1;
        end
        priv_mode = 2'd3; #1; // M-mode MUST enable!
        if (c0_zeroize_en !== 1'b1 || c0_illegal !== 1'b0) begin
            $display("FAIL Test 8d: M-mode pp.zeroize failed to enable!");
            fail_count = fail_count + 1;
        end
        // Malformed custom-0 (funct3=7) MUST assert illegal_custom0 even in M-mode
        c0_insn = 32'h0003_778B; #1;
        if (c0_mac61_en !== 1'b0 || c0_zeroize_en !== 1'b0 || c0_illegal !== 1'b1) begin
            $display("FAIL Test 8e: malformed custom-0 not flagged illegal!");
            fail_count = fail_count + 1;
        end

        // Test 9: Constant-time fixed-latency Zkt RV64M / pp.mac61 controller (pp_ct_mul_ctrl)
        // 9a: Active-low reset clears all timing/control wires regardless of operands
        ct_rst_n = 1'b0; ct_op_valid = 1'b1; ct_op_is_mul = 1'b1; ct_op_is_mac61 = 1'b0;
        ct_cycle_cnt = 2'd0; ct_rs1_val = 64'd0; ct_rs2_val = 64'd0; #1;
        if (ct_mul_busy !== 1'b0 || ct_mul_stall !== 1'b0 || ct_mul_done !== 1'b0 ||
            ct_early_exit_en !== 1'b0 || ct_next_cycle_cnt !== 2'd0) begin
            $display("FAIL Test 9a: pp_ct_mul_ctrl did not clear under reset (rs1=0)!");
            fail_count = fail_count + 1;
        end
        ct_rs1_val = 64'hDEAD_BEEF_CAFE_BABE; ct_rs2_val = 64'h1234_5678_9ABC_DEF0; #1;
        if (ct_mul_busy !== 1'b0 || ct_mul_stall !== 1'b0 || ct_mul_done !== 1'b0 ||
            ct_early_exit_en !== 1'b0 || ct_next_cycle_cnt !== 2'd0) begin
            $display("FAIL Test 9a2: pp_ct_mul_ctrl did not clear under reset (nonzero)!");
            fail_count = fail_count + 1;
        end

        // 9b/9c: Fixed 4-cycle schedule (0->1->2->3->0) for BOTH RV64M mul (ct_op_sel=0)
        // and custom-0 pp.mac61 (ct_op_sel=1) must be bit-identical across rs1=0/rs2=0
        // vs arbitrary non-zero operands, with early_exit_en === 1'b0 on every cycle.
        ct_rst_n = 1'b1; ct_op_valid = 1'b1;
        for (ct_op_sel = 0; ct_op_sel < 2; ct_op_sel = ct_op_sel + 1) begin
            ct_op_is_mul   = (ct_op_sel == 0) ? 1'b1 : 1'b0;
            ct_op_is_mac61 = (ct_op_sel == 1) ? 1'b1 : 1'b0;
            for (ct_cyc = 0; ct_cyc < 4; ct_cyc = ct_cyc + 1) begin
                ct_cycle_cnt = ct_cyc[1:0];
                exp_ct_done  = (ct_cyc == 3) ? 1'b1 : 1'b0;
                exp_ct_stall = (ct_cyc == 3) ? 1'b0 : 1'b1;
                exp_ct_next  = (ct_cyc == 3) ? 2'd0 : (ct_cyc[1:0] + 2'd1);

                // Operand pair 0: rs1=0, rs2=0 (target of early-exit timing bugs!)
                ct_rs1_val = 64'd0; ct_rs2_val = 64'd0; #1;
                ref_busy  = ct_mul_busy;
                ref_stall = ct_mul_stall;
                ref_done  = ct_mul_done;
                ref_early = ct_early_exit_en;
                ref_next  = ct_next_cycle_cnt;
                if (ct_mul_busy !== 1'b1 || ct_mul_stall !== exp_ct_stall ||
                    ct_mul_done !== exp_ct_done || ct_early_exit_en !== 1'b0 ||
                    ct_next_cycle_cnt !== exp_ct_next) begin
                    $display("FAIL Test 9b: op=%0d cyc=%0d rs1=0 schedule mismatch!", ct_op_sel, ct_cyc);
                    fail_count = fail_count + 1;
                end

                // Operand pair 1: arbitrary non-zero 64-bit secrets
                ct_rs1_val = 64'hDEAD_BEEF_CAFE_BABE; ct_rs2_val = 64'h1234_5678_9ABC_DEF0; #1;
                if (ct_mul_busy !== ref_busy || ct_mul_stall !== ref_stall ||
                    ct_mul_done !== ref_done || ct_early_exit_en !== 1'b0 ||
                    ct_early_exit_en !== ref_early || ct_next_cycle_cnt !== ref_next) begin
                    $display("FAIL Test 9c: op=%0d cyc=%0d operand-dependent timing leak!", ct_op_sel, ct_cyc);
                    fail_count = fail_count + 1;
                end

                // Operand pair 2: rs1=0, rs2=all-ones
                ct_rs1_val = 64'd0; ct_rs2_val = 64'hFFFF_FFFF_FFFF_FFFF; #1;
                if (ct_mul_busy !== ref_busy || ct_mul_stall !== ref_stall ||
                    ct_mul_done !== ref_done || ct_early_exit_en !== 1'b0 ||
                    ct_next_cycle_cnt !== ref_next) begin
                    $display("FAIL Test 9d: op=%0d cyc=%0d rs1=0/rs2=max mismatch!", ct_op_sel, ct_cyc);
                    fail_count = fail_count + 1;
                end

                // Operand pair 3: rs1=1, rs2=0
                ct_rs1_val = 64'd1; ct_rs2_val = 64'd0; #1;
                if (ct_mul_busy !== ref_busy || ct_mul_stall !== ref_stall ||
                    ct_mul_done !== ref_done || ct_early_exit_en !== 1'b0 ||
                    ct_next_cycle_cnt !== ref_next) begin
                    $display("FAIL Test 9e: op=%0d cyc=%0d rs1=1/rs2=0 mismatch!", ct_op_sel, ct_cyc);
                    fail_count = fail_count + 1;
                end
            end
        end

        // 9f: Non-multiply instruction stays idle regardless of operands
        ct_op_is_mul = 1'b0; ct_op_is_mac61 = 1'b0; ct_cycle_cnt = 2'd3;
        ct_rs1_val = 64'd0; ct_rs2_val = 64'hAAAA_5555_AAAA_5555; #1;
        if (ct_mul_busy !== 1'b0 || ct_mul_stall !== 1'b0 || ct_mul_done !== 1'b0 ||
            ct_early_exit_en !== 1'b0 || ct_next_cycle_cnt !== 2'd0) begin
            $display("FAIL Test 9f: non-mul instruction asserted mul control wires!");
            fail_count = fail_count + 1;
        end

        // Test 10: signed Q4.11 products (pp_q411_mac_tile)
        q_rst_n = 1'b1; q_op_valid = 1'b1; q_cycle_cnt = 2'd3;
        q_edge[0] = -16'sd32768; q_edge[1] = -16'sd32767; q_edge[2] = -16'sd2048;
        q_edge[3] = -16'sd1;     q_edge[4] = 16'sd0;      q_edge[5] = 16'sd1;
        q_edge[6] = 16'sd2048;   q_edge[7] = 16'sd32766;  q_edge[8] = 16'sd32767;
        // 10a: every pair of edge values, from a zero, a positive and a negative sum
        for (q_i = 0; q_i < 9; q_i = q_i + 1)
            for (q_j = 0; q_j < 9; q_j = q_j + 1) begin
                check_q411(q_edge[q_i], q_edge[q_j], 64'sd0);
                check_q411(q_edge[q_i], q_edge[q_j], 64'sd4398046511104);
                check_q411(q_edge[q_i], q_edge[q_j], -64'sd4398046511104);
            end
        // 10b: a running sum of 4,096 pseudo-random products (fixed seed)
        q_seed = 32'd411; q_sum = 64'sd0;
        for (q_i = 0; q_i < 4096; q_i = q_i + 1) begin
            check_q411($random(q_seed), $random(q_seed), q_sum);
            q_sum = $signed(q_acc_next);
        end
        // 10c: the known answer that the unsigned multiplier missed: -1 * 1 = -1, not 65535
        q_w = 16'hFFFF; q_x = 16'h0001; q_acc = 64'd0; #1;
        if (q_acc_next !== 64'hFFFF_FFFF_FFFF_FFFF || q_done !== 1'b1 || q_early !== 1'b0) begin
            $display("FAIL Test 10c: -1 * 1 gave %0d", $signed(q_acc_next));
            fail_count = fail_count + 1;
        end

        // Test 11: Tiny Tapeout wrapper (tt_um_physproof_guard)
        // uo_out = {zeroize_en, vault_we, vault_ce, in_vault, pmp_locked, mac_ok, tag[1:0]}
        tt_ui = 8'h00; tt_uio = 8'h00; tt_ena = 1'b1; tt_clk = 1'b0; tt_rst_n = 1'b1; #1;
        tt_rst_n = 1'b0; #1; tt_rst_n = 1'b1;
        check_tt(8'b0000_0111, 8'h00); // 11a: reset loads k1=7, k2=13, msg=42, and 7*42+13 = 307 is the expected tag
        // 11b: the Vault gate, with 0x8000_1008 on the address pins
        tt_ui = 8'h80; tt_uio = 8'hC7; check_tt(8'b1111_0111, 8'hEF); // M-mode write and zeroize
        tt_uio = 8'h87;                check_tt(8'b1011_0111, 8'hEF); // M-mode read
        tt_uio = 8'hC4;                check_tt(8'b0001_0111, 8'h00); // the same in U-mode
        tt_uio = 8'h47;                check_tt(8'b1001_0111, 8'h00); // M-mode, denied by the PMP
        tt_uio = 8'hCB;                check_tt(8'b1000_0111, 8'h00); // M-mode, 0x8000_2008 is outside the Vault
        // 11c: message bytes shift in; pp_mac61_unit (Test 4) with the wrapper's keys gives the expected tag bits
        k1 = 64'd7; k2 = 64'd13; exp_tag = 64'd307; tt_msg = 64'd42; tt_seed = 32'd61;
        for (tt_i = 0; tt_i < 256; tt_i = tt_i + 1) begin
            clock_tt($random(tt_seed), 8'h00);
            tt_msg = {tt_msg[55:0], tt_ui};
            msg = tt_msg;
            #1 check_tt({5'b00000, verify_ok, tag_out[1:0]}, 8'h00);
        end
        // 11d: eight bytes that spell 42 replace the whole message
        for (tt_i = 0; tt_i < 7; tt_i = tt_i + 1) clock_tt(8'h00, 8'h00);
        clock_tt(8'h2A, 8'h00); check_tt(8'b0000_0111, 8'h00);
        // 11e: nothing is stored while ena is low
        tt_ena = 1'b0;
        clock_tt(8'h01, 8'h00); check_tt(8'b0000_0111, 8'h00);
        clock_tt(8'h9D, 8'hC0); check_tt(8'b0000_0111, 8'h00);
        tt_ena = 1'b1;
        // 11f: the PMP byte: written while unlocked, then locked until reset; the message stays as it is
        clock_tt(8'h18, 8'hC0); check_tt(8'b0000_0111, 8'h00);
        clock_tt(8'h9D, 8'hC0); check_tt(8'b0000_1111, 8'h00);
        clock_tt(8'h00, 8'hC0); check_tt(8'b0000_1111, 8'h00);
        clock_tt(8'h01, 8'h00); check_tt(8'b0000_1000, 8'h00); // msg = 42*256+1: tag 75284, low bits 00
        tt_rst_n = 1'b0;        check_tt(8'b0000_0111, 8'h00); // 11g: reset needs no clock edge
        tt_rst_n = 1'b1;

        if (fail_count == 0) begin
            $display("RTL_TB_OK: All 10 PhysProof-SoC Verilog hardware gates passed!");
        end else begin
            $display("RTL_TB_FAIL: %0d failures", fail_count);
            $fatal;
        end
        $finish;
    end
endmodule
