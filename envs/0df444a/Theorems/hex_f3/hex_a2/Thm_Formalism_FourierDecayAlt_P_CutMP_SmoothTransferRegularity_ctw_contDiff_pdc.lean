-- Prove2me | Theorems.hex_f3.hex_a2.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_ctw_contDiff_pdc
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_contDiff_pdc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:14.060638+00:00
-- url     : https://prove2.me/theorems/f3a2baa4-2fd0-54d4-8931-4467343a1237
-- title:
--   Smooth Transfer Regularity: ctw cont Diff pdc
-- statement:
--   The Smooth Transfer Regularity construction uses the ctw cont Diff pdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L98-L105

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_contDiff_pdc (l : List (Fin d)) {ψ : (Fin d → ℝ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (pdc l ψ) := by sorry
