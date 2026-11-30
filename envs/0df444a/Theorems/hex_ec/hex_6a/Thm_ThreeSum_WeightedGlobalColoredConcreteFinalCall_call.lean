-- Prove2me | Theorems.hex_ec.hex_6a.Thm_ThreeSum_WeightedGlobalColoredConcreteFinalCall_call
-- name    : ThreeSum.WeightedGlobalColoredConcreteFinalCall.call
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T02:40:06.602447+00:00
-- url     : https://prove2.me/theorems/ec6abf77-3163-4ddb-bb6c-5f097f50085a
-- title:
--   Weighted Global Colored Concrete Final Call: call
-- statement:
--   Literal procedure240+reportingMain runs the complete final reporter.
--   All semantic inputs are the actual terminal loop receipt.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryColoredConcreteFinalCall.lean#L56-L105
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryColoredConcreteFinalCall.lean#L56-L105

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_7f.hex_0c.Def_Submission_Weighted_Global_TernaryColoredFinalCall
import Definitions.hex_bc.hex_d3.Def_Submission_Weighted_Global_TernaryColoredFinalReady
import Definitions.hex_1b.hex_a7.Def_Submission_Weighted_Global_TernaryColoredConcreteFinalCall
import Theorems.hex_f2.hex_2e.Thm_Light_Ends_call
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_Karatsuba_CoeffBound_mem
import Theorems.hex_3c.hex_43.Thm_ThreeSum_WeightedGlobalArenaFinalBounds_cells
import Theorems.hex_9a.hex_bd.Thm_ThreeSum_WeightedGlobalArenaPhaseBudget_threshold
import Theorems.hex_8e.hex_31.Thm_ThreeSum_WeightedGlobalArenaPhaseFrames_output
import Theorems.hex_88.hex_f8.Thm_ThreeSum_WeightedGlobalArenaQueryTimeMonotone_selected
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_88.hex_70.Thm_ThreeSum_WeightedGlobalArenaSelectedCollisions_selected
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalColoredConcreteFinalCall
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalConcreteProfile WeightedGlobalLocalParameters WeightedGlobalColoredLoopSetup
open WeightedGlobalColoredTerminalReceipt WeightedGlobalColoredFinalReady
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable {κ : ℕ}
variable (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (initial : ℕ → ℤ)
variable [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]

theorem ThreeSum.WeightedGlobalColoredConcreteFinalCall.call {lim : Limits} {d : ℕ} (ν : ℕ → ℤ) (loc : ℕ → ℤ)
    (header : ℕ) (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n ^ κ) A B C)
    (hinputs : WeightedGlobalArenaFixedParameters.InputGuards P.K P.m P.radix κ n)
    (H : Ready P n free menu c A B C initial lim d ν) (T : Receipt P n free menu c A B C initial ν)
    (hloc5 : loc 5 = (header : ℤ)) (hloc6 : loc 6 = ((input P n free A B C).free : ℤ)) (hloc7 : loc 7 = (cells P n : ℤ))
    (hloc10 : loc 10 = (addr (input P n free A B C).free (cells P n) 1 : ℤ))
    (hloc12 : loc 12 = ((P.p ^ (rounds P n) : ℕ) : ℤ)) (hloc14 : loc 14 = ((2 * N P.m (rounds P n) : ℕ) : ℤ))
    (hheader :
      Seg ν header
        [(LightTernaryColorPrelude.av free n : ℤ), A.length, LightTernaryColorPrelude.bv free n, B.length,
          LightTernaryColorPrelude.cv free n, C.length])
    (hheaderSpace : header + 6 ≤ lim.space) :
    Ends lim P.color d
      (.call (252 + WeightedGlobalExecutable.reportingMain (p := P.p) P.K) LightWeightedGlobalColoredSolver.postArgs 0)
      ⟨loc, ν⟩
      (673 +
        LightWeightedGlobalPreparedPostSelection.time
          (WeightedGlobalArenaSourceSetup.setup (r := rounds P n) P.maps P.threshold P.cap P.output
            (selected P n free menu c A B C initial))
          P.H (cleanup P n free A B C) (keysB P n free menu c A B C initial) (keysC P n free menu c A B C initial))
      (fun σ =>
        σ.loc 0 =
            (if ∃ i < A.length, ∃ j < B.length, ∃ k < C.length, C.getD k 0 = A.getD i 0 + B.getD j 0 then 1 else 0 :
              ℤ) ∧
          Kept ν σ.mem (addr (input P n free A B C).free (cells P n) 6)) := by sorry
