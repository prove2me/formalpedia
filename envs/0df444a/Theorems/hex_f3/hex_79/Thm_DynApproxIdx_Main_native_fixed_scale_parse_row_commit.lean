-- Prove2me | Theorems.hex_f3.hex_79.Thm_DynApproxIdx_Main_native_fixed_scale_parse_row_commit
-- name    : DynApproxIdx.Main.native_fixed_scale_parse_row_commit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T22:05:47.718952+00:00
-- url     : https://prove2.me/theorems/f37939ff-868c-54ce-b2a4-fcd928ad0770
-- title:
--   A fixed-scale word RAM commits the exact recompression row replacement into the shared directory
-- statement:
--   The native program implements a complete row replacement on the shared persistent layout, including selection and commit. Earlier reachable trees keep their source and two companion measures. Every other pass row is untouched. At a lifetime depth H, a local patch of at most 2H+1 tokens needs at most 2220(3H+4)^3 fresh words and 190000(3H+4)^4 bounded commands, uniformly over modes, payloads and cuts.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_dd.hex_f0.Def_DynApproxIdx_Main_DirectoryParseRepair

namespace DynApproxIdx.Main

open DynBrooks DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM

theorem native_fixed_scale_parse_row_commit (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List NativeReplacementTree.Row) (old : Finset ℕ) :
    let x':=splice orderOps x i n (build width side rs);let code:=DirectoryParseRepair.program mode;let L:=3*H+4
    code.room ∧
    (∀s : NatState,DirectoryParseRepair.Input mode a j H D top U q row x i n width side rs old s → rs.length ≤ 2*H+1 →
      ∃ (cost words : ℕ) (d : NatState) (done : Finset ℕ),BEval a.R code s cost d ∧ cost ≤ 190000*L^4 ∧ words ≤ 2220*L^3 ∧
        DirectoryParseRepair.Output mode a j H D top words row x' old done s d) ∧
    (∀ (σ w : ℕ),a.R=cap σ → 8*(code.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (code.emit.code pc) →
      DirectoryParseRepair.Input mode a j H D top U q row x i n width side rs old (FixedScaleController.observe c) → rs.length ≤ 2*H+1 →
      ∃ (steps words : ℕ) (done : Finset ℕ),steps ≤ (code.emit.size+2)*(190000*L^4) ∧ words ≤ 2220*L^3 ∧
        let d:=run P ω c steps;d.pc=pc+code.emit.size ∧ DirectoryParseRepair.Output mode a j H D top words row x' old done (FixedScaleController.observe c) (FixedScaleController.observe d) ∧
        (∀l<steps,¬IsCompleted P (run P ω c l)) ∧ ∀ l ≤ steps,(run P ω c l).coinPos=c.coinPos ∧ usedCells (run P ω c l) ≤ usedCells c+l) ∧
    (∀ (op : FragmentPass) (dec : ℕ→ParseSymbol),let measures:=MeasuredParseEndpoints.ops op;let label:=fun v : Entry=>dec v.2
      MeasuredSequenceRelabelling.seq measures label x'=splice measures (MeasuredSequenceRelabelling.seq measures label x) i n (LocalParseSplice.fromList op (rs.map (fun r=>dec r.2)))) := by sorry

end DynApproxIdx.Main
