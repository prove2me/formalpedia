-- Prove2me | Theorems.hex_fd.hex_65.Thm_GlobalTheory_T_metric_determined_by_curvature_zero_section
-- name    : GlobalTheory.T.metric_determined_by_curvature_zero_section
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:36.792808+00:00
-- url     : https://prove2.me/theorems/fd652fed-63ee-47a7-b95f-71c95c223b1b
-- title:
--   T: metric determined by curvature zero section
-- statement:
--   The T construction uses the metric determined by curvature zero section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricDeterminedByCurvatureZeroSectionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricDeterminedByCurvatureZeroSectionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_89.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSection
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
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

theorem GlobalTheory.T.metric_determined_by_curvature_zero_section : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (h₁ h₂ : Pt E g → ℝ), IsMetric B τ (stdLat g) j h₁ → IsMetric B τ (stdLat g) j h₂ → (∀ P ∈ cov B g, ∀ v w : Pt E g, ddc (fun Q => Real.log (h₁ Q)) P v w = ddc (fun Q => Real.log (h₂ Q)) P v w) → (∀ b ∈ B, h₁ (zeroSec g b) = h₂ (zeroSec g b)) → Set.EqOn h₁ h₂ (cov B g) := by sorry
