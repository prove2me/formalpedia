-- Prove2me | Theorems.hex_f3.hex_6c.Thm_GlobalTheory_T_curvature_reframed_metric_eq
-- name    : GlobalTheory.T.curvature_reframed_metric_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:40:14.24088+00:00
-- url     : https://prove2.me/theorems/f36c2881-507c-5714-ba8a-b1e5629aa76d
-- title:
--   T: curvature reframed metric eq
-- statement:
--   The T construction uses the curvature reframed metric eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureReframedMetricEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvatureReframedMetricEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_89.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEq
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_8f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.curvature_reframed_metric_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ) (β : Fin n → E) (b : E) (u : ℝ) (f : (Fin g → ℂ) → Ext (n + n + g)), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → b ∈ B → ContDiff ℝ ∞ f → ∀ z, curv τ (fun P => h (reframe τ γ P)) β b u (fun y => frameMap n (den γ (τ b)) (f (y ᵥ* (den γ (τ b))⁻¹))) z = frameMap n (den γ (τ b)) (curv (fun b => moeb γ (τ b)) h β b u f (z ᵥ* (den γ (τ b))⁻¹)) := by sorry
