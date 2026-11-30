-- Prove2me | Theorems.hex_e6.hex_94.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalColoredFinishCall_finish
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredFinishCall.finish
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T22:33:51.531205+00:00
-- url     : https://prove2.me/theorems/e6944d71-fc70-4e12-8ef3-9940b437fac4
-- title:
--   finish
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryColoredFinishCall.lean#L49-L122
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryColoredFinishCall.lean#L49-L122

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_ab.hex_ab.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredConcreteFinalCall
import Definitions.hex_c6.hex_47.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredLookupDepth
import Definitions.hex_21.hex_6b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryColoredFinishCall
import Theorems.hex_f2.hex_2e.Thm_Light_Ends_call
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_Karatsuba_CoeffBound_mem
import Theorems.hex_b0.hex_01.Thm_ThreeSum_TernarySourceExecutionFactory_Seed_finish
import Theorems.hex_10.hex_f9.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalPreparedPostSelection_Inputs_finish
import Theorems.hex_d4.hex_c4.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaFinalBounds_cells
import Theorems.hex_b5.hex_e6.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaFixedParameters_cutoff
import Theorems.hex_0a.hex_45.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseBudget_threshold
import Theorems.hex_cf.hex_38.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPhaseFrames_output
import Theorems.hex_8c.hex_27.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaQueryTimeMonotone_selected
import Theorems.hex_35.hex_4e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_d1.hex_7d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSelectedCollisions_selected
import Theorems.hex_e7.hex_eb.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalColoredConcreteFinalCall_call
import Theorems.hex_85.hex_a5.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedSourceCountExecutionFactory_Seed_finish
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum
  WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredFinishCall
open Light WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup WeightedGlobalArenaLayout
open WeightedGlobalLocalParameters WeightedGlobalArenaSourceSetup WeightedGlobalColoredTerminalReceipt
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {κ : ℕ}

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalColoredFinishCall.finish {lim : Limits}
    {d header : ℕ} (P : Profile κ) (n free menu c : ℕ) (A B C oldA oldB oldC : List ℤ) (initial ν loc : ℕ → ℤ)
    [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
    (NA : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.av free n) n oldA A)
    (NB : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.bv free n) n oldB B)
    (NC : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.cv free n) n oldC C)
    (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n ^ κ) A B C) (hcutoff : P.cutoff ≤ n)
    (hok :
      (WeightedGlobalArenaAllocationResources.need P.allocation n (n ^ κ)).Ok lim (input P n free A B C).free (d + 3))
    (Hloop :
      WeightedGlobalArenaLoop.Invariant (WeightedGlobalColoredLoopSetup.setup P n free menu c A B C initial)
        (rounds P n) ν)
    (hheader :
      Seg initial header
        (LightWeightedGlobalColorPreparationProof.header free n (n ^ κ) (rounds P n) (J P n) (q P n) menu A B C))
    (hheaderEnd : header + 19 ≤ (input P n free A B C).free) (h5 : loc 5 = (header : ℤ))
    (h6 : loc 6 = ((input P n free A B C).free : ℤ)) (h7 : loc 7 = (cells P n : ℤ))
    (h10 : loc 10 = (addr (input P n free A B C).free (cells P n) 1 : ℤ))
    (h12 : loc 12 = ((P.p ^ (rounds P n) : ℕ) : ℤ)) :
    Ends lim P.color d
      (_root_.Light.Stmt.seq
        (.set 13
          ((_root_.Light.Expr.op _root_.Light.Op.mul) (k (fixedLength P.m)) (LightWeightedGlobalColoredSolver.H 15)))
        (_root_.Light.Stmt.seq (.set 14 ((_root_.Light.Expr.op _root_.Light.Op.mul) (k 2) (v 13)))
          (.call (252 + WeightedGlobalExecutable.reportingMain (p := P.p) P.K) LightWeightedGlobalColoredSolver.postArgs
            0)))
      ⟨loc, ν⟩
      (1000 +
        LightWeightedGlobalPreparedPostSelection.time
          (WeightedGlobalArenaSourceSetup.setup (r := rounds P n) P.maps P.threshold P.cap P.output
            (WeightedGlobalColoredFinalReady.selected P n free menu c A B C initial))
          P.H (WeightedGlobalColoredFinalReady.cleanup P n free A B C) (keysB P n free menu c A B C initial)
          (keysC P n free menu c A B C initial))
      (fun σ =>
        σ.loc 0 =
            (if ∃ i < A.length, ∃ j < B.length, ∃ k < C.length, C.getD k 0 = A.getD i 0 + B.getD j 0 then 1 else 0 :
              ℤ) ∧
          Kept initial σ.mem (input P n free A B C).free) := by sorry
