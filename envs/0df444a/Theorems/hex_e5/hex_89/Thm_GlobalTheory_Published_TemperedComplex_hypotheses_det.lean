-- Prove2me | Theorems.hex_e5.hex_89.Thm_GlobalTheory_Published_TemperedComplex_hypotheses_det
-- name    : GlobalTheory.Published.TemperedComplex.hypotheses_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:53.826482+00:00
-- url     : https://prove2.me/theorems/e5895631-3510-550a-89c8-524ac3116104
-- title:
--   Tempered Complex: hypotheses det
-- statement:
--   The Tempered Complex construction uses the hypotheses det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HypothesesDet.lean#L81-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HypothesesDet.lean#L81-L103

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HypothesesDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.FlagMeas.Model
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedComplex
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.TemperedComplex.hypotheses_det : IsIsoFlag e2 (fun _ => 1) W2 ∧ glPart e2 W2 ≠ ⊥ ∧
    IsURepOn (mats (glPart e2 W2)) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
    IsIrredOn (mats (glPart e2 W2)) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
    ∃ ν : Measure (glPart e2 W2), ν.IsHaarMeasure ∧ ∀ v w : ℂ, ∀ r : ℝ, 0 < r →
      Integrable (fun g : glPart e2 W2 => ‖⟪v, ((uMat g.1).det • (1 : ℂ →L[ℂ] ℂ)) w⟫_ℂ‖ ^ (2 + r)) ν := by sorry
