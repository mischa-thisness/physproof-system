`timescale 1ns/1ps
// =============================================================================
// PhysProof-SoC v0.5 — Deterministic Lean-Driven RTL Testbench (Icarus Verilog)
// Executes Lean-generated expected vectors (`rtl/tb_vectors.vh`, emitted by
// `lake exe emit_tb_vectors` from PhysProofSoC.TbVectors) across all 15 modules:
//   1. pp_vault_gate         -> RtlIr.pmpVaultGateModule
//   2. pp_pmp_lock_byte      -> RtlIr.pmpLockByteModule
//   3. pp_mac61_unit         -> Mac61Tile.hwMac61 / hwMac61Verify
//   4. pp_mac61_seq          -> Mac61Seq.mac61SeqRun (+ mid-flight restart & reset)
//   5. pp_custom0_dec        -> RtlIr.custom0DecoderModule (all 6 outputs)
//   6. pp_ct_mul_ctrl        -> RtlIr.ctMulCtrlModule (exhaustive 64 control tuples)
//   7. pp_q411_mac_tile      -> Q411Ir (pp_q411_mul16 + pp_q411_mac_ctrl)
//   8. pp_popcount8          -> LandauerTile.popcount64 (exhaustive 256 inputs)
//   9. pp_landauer_counter   -> LandauerTile.bitErasures / bitToggles
//  10. pp_pmp_entry          -> PhysProofISA.Rv64.pmpEntryMatch (OFF/TOR/NA4/NAPOT)
//  11. pp_pmp_firewall       -> PhysProofISA.Rv64.pmpAllowRaw (dynamic 4-entry)
//  12. pp_pmp_firewall8      -> PhysProofISA.Stage3.pmpAllow8Raw (dynamic 8-entry)
//  13. tt_um_physproof_guard -> clocked cycle-by-cycle wrapper with pp_mac61_seq
// =============================================================================

module tb_physproof_soc;
    integer fail_count;
    integer vec_count;
    integer lean_vec_count;

    // 1. Vault Gate signals
    reg  [1:0]  vg_priv;
    reg  [63:0] vg_addr;
    reg         vg_wr;
    reg         vg_pmp;
    reg  [63:0] vg_raw;
    reg         vg_zreq;
    wire        vg_in, vg_ce, vg_we, vg_ze;
    wire [63:0] vg_rdata;
    pp_vault_gate u_vgate (
        .priv_mode(vg_priv), .addr(vg_addr), .is_write(vg_wr), .pmp_allow(vg_pmp),
        .vault_raw_rdata(vg_raw), .zeroize_req(vg_zreq),
        .in_vault(vg_in), .vault_ce(vg_ce), .vault_we(vg_we),
        .vault_rdata_bus(vg_rdata), .vault_zeroize_en(vg_ze)
    );

    // 2. PMP Lock Byte signals
    reg  [7:0] lb_old, lb_new;
    wire       lb_locked;
    wire [7:0] lb_next;
    pp_pmp_lock_byte u_lock (
        .old_cfg(lb_old), .new_cfg(lb_new), .locked(lb_locked), .next_cfg(lb_next)
    );

    // 3. Combinational MAC61 Unit signals
    reg  [63:0] mu_k1, mu_k2, mu_msg, mu_exp;
    wire [63:0] mu_tag;
    wire        mu_ok;
    pp_mac61_unit u_mac (
        .k1(mu_k1), .k2(mu_k2), .msg(mu_msg), .expected_tag(mu_exp),
        .tag_out(mu_tag), .verify_ok(mu_ok)
    );

    // 4. Multi-Cycle MAC61 Unit signals (pp_mac61_seq)
    reg         ms_clk, ms_rst, ms_start;
    reg  [63:0] ms_k1, ms_k2, ms_msg, ms_exp;
    wire        ms_busy, ms_done, ms_ok;
    wire [63:0] ms_tag;
    pp_mac61_seq u_mac_seq (
        .clk(ms_clk), .rst(ms_rst), .start(ms_start),
        .k1(ms_k1), .k2(ms_k2), .msg(ms_msg), .expected_tag(ms_exp),
        .busy(ms_busy), .done(ms_done), .tag_out(ms_tag), .verify_ok(ms_ok)
    );

    // 5. Custom-0 Decoder signals (all 6 outputs checked)
    reg  [31:0] c0_insn;
    reg  [1:0]  c0_priv;
    wire        c0_is_c0, c0_is_mac, c0_is_z, c0_mac_en, c0_z_en, c0_ill;
    pp_custom0_dec u_c0dec (
        .insn(c0_insn), .priv_mode(c0_priv),
        .is_custom0(c0_is_c0), .is_pp_mac61(c0_is_mac), .is_pp_zeroize(c0_is_z),
        .mac61_en(c0_mac_en), .zeroize_en(c0_z_en), .illegal_custom0(c0_ill)
    );

    // 6. Constant-Time Multiply Controller signals
    reg         ct_rst_n, ct_op_valid, ct_op_is_mul, ct_op_is_mac61;
    reg  [1:0]  ct_cycle_cnt;
    reg  [63:0] ct_rs1_val, ct_rs2_val;
    wire        ct_mul_busy, ct_mul_stall, ct_mul_done, ct_early_exit_en;
    wire [1:0]  ct_next_cycle_cnt;
    pp_ct_mul_ctrl u_ctmul (
        .rst_n(ct_rst_n), .op_valid(ct_op_valid),
        .op_is_mul(ct_op_is_mul), .op_is_mac61(ct_op_is_mac61),
        .cycle_cnt(ct_cycle_cnt), .rs1_val(ct_rs1_val), .rs2_val(ct_rs2_val),
        .mul_busy(ct_mul_busy), .mul_stall(ct_mul_stall), .mul_done(ct_mul_done),
        .early_exit_en(ct_early_exit_en), .next_cycle_cnt(ct_next_cycle_cnt)
    );

    // 7. Q4.11 Multiply-Accumulate Tile signals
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

    // 8. 8-bit Popcount Cell signals
    reg  [7:0] pc_x;
    wire [3:0] pc_cnt;
    pp_popcount8 u_pop8 (
        .x(pc_x), .count(pc_cnt)
    );

    // 9. Landauer Counter signals
    reg  [63:0] lc_old, lc_new;
    wire [6:0]  lc_erase, lc_toggle;
    pp_landauer_counter u_land (
        .old_val(lc_old), .new_val(lc_new),
        .erasure_delta(lc_erase), .toggle_delta(lc_toggle)
    );

    // 10. Single PMP Entry Matcher signals
    reg  [7:0]  pe_cfg;
    reg  [63:0] pe_prev, pe_cur, pe_pa;
    wire        pe_matched;
    pp_pmp_entry u_pe (
        .cfg(pe_cfg), .prev_addr(pe_prev), .cur_addr(pe_cur), .pa(pe_pa),
        .matched(pe_matched)
    );

    // 11. 4-Entry PMP Firewall signals (dynamically driven)
    reg  [1:0]  fw4_priv;
    reg  [63:0] fw4_cfg, fw4_a0, fw4_a1, fw4_a2, fw4_a3, fw4_pa;
    reg  [7:0]  fw4_mask;
    wire        fw4_allow;
    wire [3:0]  fw4_locks;
    pp_pmp_firewall u_fw (
        .priv_mode(fw4_priv), .pmpcfg0(fw4_cfg),
        .pmpaddr0(fw4_a0), .pmpaddr1(fw4_a1), .pmpaddr2(fw4_a2), .pmpaddr3(fw4_a3),
        .paddr(fw4_pa), .access_mask(fw4_mask),
        .allow_out(fw4_allow), .lock_bits(fw4_locks)
    );

    // 12. 8-Entry PMP Firewall signals (dynamically driven)
    reg  [1:0]  fw8_priv;
    reg  [63:0] fw8_cfg, fw8_a0, fw8_a1, fw8_a2, fw8_a3, fw8_a4, fw8_a5, fw8_a6, fw8_a7, fw8_pa;
    reg  [7:0]  fw8_mask;
    wire        fw8_allow;
    wire [7:0]  fw8_locks;
    pp_pmp_firewall8 u_fw8 (
        .priv_mode(fw8_priv), .pmpcfg0(fw8_cfg),
        .pmpaddr0(fw8_a0), .pmpaddr1(fw8_a1), .pmpaddr2(fw8_a2), .pmpaddr3(fw8_a3),
        .pmpaddr4(fw8_a4), .pmpaddr5(fw8_a5), .pmpaddr6(fw8_a6), .pmpaddr7(fw8_a7),
        .paddr(fw8_pa), .access_mask(fw8_mask),
        .allow_out(fw8_allow), .lock_bits(fw8_locks)
    );

    // 13. Clocked Tiny Tapeout Wrapper signals (with pp_mac61_seq)
    reg  [7:0]  tt_ui, tt_uio;
    reg         tt_ena, tt_clk, tt_rst_n;
    wire [7:0]  tt_uo, tt_uio_out, tt_uio_oe;
    tt_um_physproof_guard u_tt (
        .ui_in(tt_ui), .uo_out(tt_uo), .uio_in(tt_uio),
        .uio_out(tt_uio_out), .uio_oe(tt_uio_oe),
        .ena(tt_ena), .clk(tt_clk), .rst_n(tt_rst_n)
    );

    // =========================================================================
    // Verification Tasks Invoked by Lean-Generated `rtl/tb_vectors.vh`
    // =========================================================================

    task check_vault_gate;
        input [1:0]  ipriv;
        input [63:0] iaddr;
        input        iwr, ipmp;
        input [63:0] iraw;
        input        izreq;
        input        e_in, e_ce, e_we;
        input [63:0] e_rd;
        input        e_ze;
        begin
            vg_priv = ipriv; vg_addr = iaddr; vg_wr = iwr;
            vg_pmp = ipmp; vg_raw = iraw; vg_zreq = izreq;
            #1;
            vec_count = vec_count + 1;
            if (vg_in !== e_in || vg_ce !== e_ce || vg_we !== e_we ||
                vg_rdata !== e_rd || vg_ze !== e_ze) begin
                $display("FAIL pp_vault_gate: priv=%0d addr=%h wr=%b pmp=%b zreq=%b",
                         ipriv, iaddr, iwr, ipmp, izreq);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_pmp_lock_byte;
        input [7:0] ocfg, ncfg;
        input       e_lk;
        input [7:0] e_next;
        begin
            lb_old = ocfg; lb_new = ncfg; #1;
            vec_count = vec_count + 1;
            if (lb_locked !== e_lk || lb_next !== e_next) begin
                $display("FAIL pp_pmp_lock_byte: old=%h new=%h got lk=%b next=%h",
                         ocfg, ncfg, lb_locked, lb_next);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_mac61_unit;
        input [63:0] ik1, ik2, imsg, iexp, e_tag;
        input        e_ok;
        begin
            mu_k1 = ik1; mu_k2 = ik2; mu_msg = imsg; mu_exp = iexp; #1;
            vec_count = vec_count + 1;
            if (mu_tag !== e_tag || mu_ok !== e_ok) begin
                $display("FAIL pp_mac61_unit: k1=%h k2=%h msg=%h got tag=%h ok=%b exp=%h/%b",
                         ik1, ik2, imsg, mu_tag, mu_ok, e_tag, e_ok);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task clock_mac_seq;
        input st;
        begin
            ms_start = st; #1;
            ms_clk = 1'b1; #1;
            ms_clk = 1'b0; #1;
        end
    endtask

    task check_mac61_seq;
        input [63:0] ik1, ik2, imsg, iexp, e_tag;
        input        e_ok;
        integer step_i;
        begin
            ms_k1 = ik1; ms_k2 = ik2; ms_msg = imsg; ms_exp = iexp;
            // Clock 0: start = 1 -> enters step 1 (busy=1, done=0, verify_ok=0)
            clock_mac_seq(1'b1);
            if (ms_busy !== 1'b1 || ms_done !== 1'b0 || ms_ok !== 1'b0) begin
                $display("FAIL pp_mac61_seq step 1: busy=%b done=%b ok=%b", ms_busy, ms_done, ms_ok);
                fail_count = fail_count + 1;
            end
            // Clocks 1..4: steps 2..5 (busy=1, done=0, verify_ok=0 on every cycle)
            for (step_i = 2; step_i <= 5; step_i = step_i + 1) begin
                clock_mac_seq(1'b0);
                if (ms_busy !== 1'b1 || ms_done !== 1'b0 || ms_ok !== 1'b0) begin
                    $display("FAIL pp_mac61_seq step %0d: busy=%b done=%b ok=%b",
                             step_i, ms_busy, ms_done, ms_ok);
                    fail_count = fail_count + 1;
                end
            end
            // Clock 5: final step -> idle with done=1, tag_out=e_tag, verify_ok=e_ok
            clock_mac_seq(1'b0);
            vec_count = vec_count + 1;
            if (ms_busy !== 1'b0 || ms_done !== 1'b1 || ms_tag !== e_tag || ms_ok !== e_ok) begin
                $display("FAIL pp_mac61_seq done: k1=%h k2=%h msg=%h got busy=%b done=%b tag=%h ok=%b exp=%h/%b",
                         ik1, ik2, imsg, ms_busy, ms_done, ms_tag, ms_ok, e_tag, e_ok);
                fail_count = fail_count + 1;
            end
            // Clock 6: idle hold -> preserves tag and done
            clock_mac_seq(1'b0);
            if (ms_busy !== 1'b0 || ms_done !== 1'b1 || ms_tag !== e_tag || ms_ok !== e_ok) begin
                $display("FAIL pp_mac61_seq hold: busy=%b done=%b tag=%h ok=%b",
                         ms_busy, ms_done, ms_tag, ms_ok);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_custom0_dec;
        input [31:0] iinsn;
        input [1:0]  ipriv;
        input        e_c0, e_mac, e_z, e_men, e_zen, e_ill;
        begin
            c0_insn = iinsn; c0_priv = ipriv; #1;
            vec_count = vec_count + 1;
            if (c0_is_c0 !== e_c0 || c0_is_mac !== e_mac || c0_is_z !== e_z ||
                c0_mac_en !== e_men || c0_z_en !== e_zen || c0_ill !== e_ill) begin
                $display("FAIL pp_custom0_dec: insn=%h priv=%0d", iinsn, ipriv);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_ct_mul_ctrl;
        input        irstn, ival, imul, imac;
        input [1:0]  icyc;
        input [63:0] ir1, ir2;
        input        eb, es, ed, ee;
        input [1:0]  en;
        begin
            ct_rst_n = irstn; ct_op_valid = ival;
            ct_op_is_mul = imul; ct_op_is_mac61 = imac;
            ct_cycle_cnt = icyc; ct_rs1_val = ir1; ct_rs2_val = ir2; #1;
            vec_count = vec_count + 1;
            if (ct_mul_busy !== eb || ct_mul_stall !== es || ct_mul_done !== ed ||
                ct_early_exit_en !== ee || ct_next_cycle_cnt !== en) begin
                $display("FAIL pp_ct_mul_ctrl: rstn=%b val=%b mul=%b mac=%b cyc=%0d",
                         irstn, ival, imul, imac, icyc);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_q411_tile;
        input        irstn, ival;
        input [1:0]  icyc;
        input [15:0] iw, ix;
        input [63:0] iacc;
        input        eb, es, ed, ee;
        input [1:0]  en;
        input [63:0] eacc;
        begin
            q_rst_n = irstn; q_op_valid = ival; q_cycle_cnt = icyc;
            q_w = iw; q_x = ix; q_acc = iacc; #1;
            vec_count = vec_count + 1;
            if (q_busy !== eb || q_stall !== es || q_done !== ed ||
                q_early !== ee || q_next_cycle !== en || q_acc_next !== eacc) begin
                $display("FAIL pp_q411_mac_tile: rstn=%b val=%b cyc=%0d w=%h x=%h acc=%h got=%h exp=%h",
                         irstn, ival, icyc, iw, ix, iacc, q_acc_next, eacc);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_popcount8;
        input [7:0] ix;
        input [3:0] ec;
        begin
            pc_x = ix; #1;
            vec_count = vec_count + 1;
            if (pc_cnt !== ec) begin
                $display("FAIL pp_popcount8: x=%h got=%0d exp=%0d", ix, pc_cnt, ec);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_landauer;
        input [63:0] io, inew;
        input [6:0]  ee, et;
        begin
            lc_old = io; lc_new = inew; #1;
            vec_count = vec_count + 1;
            if (lc_erase !== ee || lc_toggle !== et) begin
                $display("FAIL pp_landauer_counter: old=%h new=%h got=%0d/%0d exp=%0d/%0d",
                         io, inew, lc_erase, lc_toggle, ee, et);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_pmp_entry;
        input [7:0]  icfg;
        input [63:0] iprev, icur, ipa;
        input        em;
        begin
            pe_cfg = icfg; pe_prev = iprev; pe_cur = icur; pe_pa = ipa; #1;
            vec_count = vec_count + 1;
            if (pe_matched !== em) begin
                $display("FAIL pp_pmp_entry: cfg=%h prev=%h cur=%h pa=%h got=%b exp=%b",
                         icfg, iprev, icur, ipa, pe_matched, em);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_pmp_fw4;
        input [1:0]  ipriv;
        input [63:0] icfg, ia0, ia1, ia2, ia3, ipa;
        input [7:0]  imask;
        input        ealw;
        input [3:0]  elks;
        begin
            fw4_priv = ipriv; fw4_cfg = icfg;
            fw4_a0 = ia0; fw4_a1 = ia1; fw4_a2 = ia2; fw4_a3 = ia3;
            fw4_pa = ipa; fw4_mask = imask; #1;
            vec_count = vec_count + 1;
            if (fw4_allow !== ealw || fw4_locks !== elks) begin
                $display("FAIL pp_pmp_firewall: priv=%0d cfg=%h pa=%h mask=%h got=%b/%b exp=%b/%b",
                         ipriv, icfg, ipa, imask, fw4_allow, fw4_locks, ealw, elks);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_pmp_fw8;
        input [1:0]  ipriv;
        input [63:0] icfg, ia0, ia1, ia2, ia3, ia4, ia5, ia6, ia7, ipa;
        input [7:0]  imask;
        input        ealw;
        input [7:0]  elks;
        begin
            fw8_priv = ipriv; fw8_cfg = icfg;
            fw8_a0 = ia0; fw8_a1 = ia1; fw8_a2 = ia2; fw8_a3 = ia3;
            fw8_a4 = ia4; fw8_a5 = ia5; fw8_a6 = ia6; fw8_a7 = ia7;
            fw8_pa = ipa; fw8_mask = imask; #1;
            vec_count = vec_count + 1;
            if (fw8_allow !== ealw || fw8_locks !== elks) begin
                $display("FAIL pp_pmp_firewall8: priv=%0d cfg=%h pa=%h mask=%h got=%b/%b exp=%b/%b",
                         ipriv, icfg, ipa, imask, fw8_allow, fw8_locks, ealw, elks);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_tt_pins;
        input [7:0] want_uo;
        input [7:0] want_uio;
        begin
            #1;
            vec_count = vec_count + 1;
            if (tt_uo !== want_uo || tt_uio_out !== want_uio || tt_uio_oe !== 8'h00) begin
                $display("FAIL tt_um_physproof_guard: ui=%h uio=%h ena=%b gave uo=%h uio_out=%h oe=%h exp uo=%h uio_out=%h",
                         tt_ui, tt_uio, tt_ena, tt_uo, tt_uio_out, tt_uio_oe, want_uo, want_uio);
                fail_count = fail_count + 1;
            end
        end
    endtask

    task check_tt_reset;
        input [7:0] ui, uio;
        input       ena;
        input [7:0] want_uo, want_uio;
        begin
            tt_ui = ui; tt_uio = uio; tt_ena = ena;
            tt_rst_n = 1'b0; #1;
            check_tt_pins(want_uo, want_uio);
            tt_rst_n = 1'b1; #1;
        end
    endtask

    task check_tt_comb;
        input [7:0] ui, uio;
        input       ena;
        input [7:0] want_uo, want_uio;
        begin
            tt_ui = ui; tt_uio = uio; tt_ena = ena;
            check_tt_pins(want_uo, want_uio);
        end
    endtask

    task check_tt_clock;
        input [7:0] ui, uio;
        input       ena;
        input [7:0] want_uo, want_uio;
        begin
            tt_ui = ui; tt_uio = uio; tt_ena = ena; #1;
            tt_clk = 1'b1; #1;
            tt_clk = 1'b0; #1;
            check_tt_pins(want_uo, want_uio);
        end
    endtask

    `include "tb_vectors.vh"

    initial begin
        fail_count = 0;
        vec_count  = 0;

        // Initialize clocked test harnesses
        ms_clk = 1'b0; ms_rst = 1'b1; ms_start = 1'b0;
        ms_k1 = 64'd0; ms_k2 = 64'd0; ms_msg = 64'd0; ms_exp = 64'd0;
        tt_clk = 1'b0; tt_rst_n = 1'b0; tt_ena = 1'b1; tt_ui = 8'h00; tt_uio = 8'h00;
        #1;
        if (ms_busy !== 1'b0 || ms_done !== 1'b0 || ms_tag !== 64'd0 || ms_ok !== 1'b0) begin
            $display("FAIL pp_mac61_seq reset state!");
            fail_count = fail_count + 1;
        end
        ms_rst = 1'b0;
        tt_rst_n = 1'b1;
        #1;

        // Run all Lean-generated deterministic vectors across all 15 modules
        run_lean_vectors;
        lean_vec_count = vec_count;

        // Dedicated mid-flight restart test on pp_mac61_seq (interrupt at step 3)
        ms_k1 = 64'h123456789ABCDEF1; ms_k2 = 64'h0F0F0F0F0F0F0F0F;
        ms_msg = 64'h1FFFFFFFFFFFFFFE; ms_exp = 64'd307;
        clock_mac_seq(1'b1); // step 1
        clock_mac_seq(1'b0); // step 2
        clock_mac_seq(1'b0); // step 3 (dirty mid-flight!)
        // Now restart cleanly with (7, 13, 42) -> must yield 307 after start + 5 clocks
        check_mac61_seq(64'd7, 64'd13, 64'd42, 64'd307, 64'd307, 1'b1);

        // Async reset mid-flight clears busy, done, tag_out, verify_ok immediately
        clock_mac_seq(1'b1); // step 1
        ms_rst = 1'b1; #1;
        if (ms_busy !== 1'b0 || ms_done !== 1'b0 || ms_tag !== 64'd0 || ms_ok !== 1'b0) begin
            $display("FAIL pp_mac61_seq async reset mid-flight!");
            fail_count = fail_count + 1;
        end
        ms_rst = 1'b0; #1;

        if (fail_count == 0) begin
            $display("RTL_TB_OK: All %0d Lean-generated PhysProof-SoC Verilog vectors (+ %0d mid-flight restart check) passed across 15 modules!", lean_vec_count, vec_count - lean_vec_count);
        end else begin
            $display("RTL_TB_FAIL: %0d failures out of %0d vectors", fail_count, vec_count);
            $fatal;
        end
        $finish;
    end
endmodule
