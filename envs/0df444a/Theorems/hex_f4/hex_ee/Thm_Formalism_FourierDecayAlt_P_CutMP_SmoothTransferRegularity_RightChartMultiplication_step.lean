-- Prove2me | Theorems.hex_f4.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_RightChartMultiplication_step
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication.step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:32:05.66792+00:00
-- url     : https://prove2.me/theorems/f4ee147f-54a8-5ce5-ac9b-8c67689554d3
-- title:
--   Right Chart Multiplication: step
-- statement:
--   The Right Chart Multiplication construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightChartHolds.lean#L65-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightChartHolds.lean#L65-L86

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_1c.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightChartHolds
import Theorems.hex_f5.hex_c9.Thm_PI_UnitaryGroupMassFormula_QmMove_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.rwcN
attribute [local instance] Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.rwcS
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication.step {k r : ℕ} {O : Set (Fin d → ℝ)} {U : Set (B.Mat k r)} {κ : (Fin d → ℝ) → B.Mat k r}
    {Φ : B.Mat k r → (Fin d → ℝ)} (hC : IsChart k r d O U κ Φ) (f : B.Mat k r → ℂ) (h : (Fin d → ℝ) → ℂ)
    (hfh : ∀ y ∈ O, f (κ y) = h y) {x : Fin d → ℝ} (hx : x ∈ O) (hh : DifferentiableAt ℝ h x)
    (c : ℝ → B.Mat k r) (v : B.Mat k r) (hc : HasDerivAt c v 0) (hc0 : c 0 = κ x)
    (hcG : ∀ t, c t ∈ B.GV k r) :
    deriv (fun t => f (c t)) 0 = fderiv ℝ h x (fderiv ℝ Φ (κ x) v) := by sorry
