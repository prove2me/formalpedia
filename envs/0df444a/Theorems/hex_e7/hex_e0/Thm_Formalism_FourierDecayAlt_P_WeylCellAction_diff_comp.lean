-- Prove2me | Theorems.hex_e7.hex_e0.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_diff_comp
-- name    : Formalism.FourierDecayAlt.P.WeylCellAction.diff_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:08:54.686492+00:00
-- url     : https://prove2.me/theorems/e7e087d4-3af8-598e-a9dd-017710895702
-- title:
--   Weyl Cell Action: diff comp
-- statement:
--   The Weyl Cell Action construction uses the diff comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellMulVecBasis.lean#L153-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellMulVecBasis.lean#L153-L166

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WeylCellAction
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.WeylCellAction.diff_comp {D : Set (Mx k r)} {f : Mx k r → E} (hS : SmoothLev k r 0 D f) {φ : (Fin r → ℂ) → Mx k r}
    (hφ : ContDiffOn ℝ ∞ φ (OmX r)) (hφG : ∀ c ∈ OmX r, φ c ∈ Glev k r 0) {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (hcD : φ c ∈ D) : DifferentiableAt ℝ (fun c' => f (φ c')) c := by sorry
