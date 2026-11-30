-- Prove2me | Theorems.hex_fb.hex_2b.Thm_GlobalTheory_T_metric_translation_pullback_flat
-- name    : GlobalTheory.T.metric_translation_pullback_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:31:40.14145+00:00
-- url     : https://prove2.me/theorems/fb2b3f96-233a-5b31-8d88-120ee5b39a3c
-- title:
--   T: metric translation pullback flat
-- statement:
--   The T construction uses the metric translation pullback flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlatStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricTranslationPullbackFlatStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ca.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.metric_translation_pullback_flat : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ), IsMetric B τ M j h → ChernIsFlat B τ h → ∀ x : Fl g, IsMetric B τ M (translPullFactor τ x j) (fun P => h (transl τ x P)) ∧ ChernIsFlat B τ (fun P => h (transl τ x P)) := by sorry
