-- Prove2me | Theorems.hex_f2.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_ctw_smooth_mul
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_smooth_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:17.705526+00:00
-- url     : https://prove2.me/theorems/f2dddf7d-b538-5a31-b5cb-2e9a63d9a0a2
-- title:
--   Smooth Transfer Regularity: ctw smooth mul
-- statement:
--   The Smooth Transfer Regularity construction uses the ctw smooth mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L140-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L140-L149

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Mathlib
import Definitions.hex_a3.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ClassicalToWeakSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_smooth_mul {U : Set (Fin d → ℝ)} (hU : IsOpen U) {a φ : (Fin d → ℝ) → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hφ : ContDiff ℝ ∞ φ) (hφU : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun y => a y * φ y) := by sorry
