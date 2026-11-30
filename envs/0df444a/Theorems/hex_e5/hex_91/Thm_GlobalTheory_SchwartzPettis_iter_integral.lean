-- Prove2me | Theorems.hex_e5.hex_91.Thm_GlobalTheory_SchwartzPettis_iter_integral
-- name    : GlobalTheory.SchwartzPettis.iter_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:05:29.953824+00:00
-- url     : https://prove2.me/theorems/e591ed7a-29e0-4a16-aa80-7fc9c8822f35
-- title:
--   Schwartz Pettis: iter integral
-- statement:
--   The Schwartz Pettis construction uses the iter integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L114-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L114-L150

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {T : Type} [MeasurableSpace T] {μ : Measure T}

theorem GlobalTheory.SchwartzPettis.iter_integral (f : T → 𝓢(V, ℂ)) (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) μ)
    (hb : ∀ n, ∃ b : T → ℝ, Integrable b μ ∧ ∀ t, SchwartzMap.seminorm ℂ 0 n (f t) ≤ b t) (n : ℕ) :
    (∀ x, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (f t) x) μ) ∧
    (∀ x, iteratedFDeriv ℝ n (fun y => ∫ t, f t y ∂μ) x = ∫ t, iteratedFDeriv ℝ n (f t) x ∂μ) ∧
    Differentiable ℝ (iteratedFDeriv ℝ n (fun y => ∫ t, f t y ∂μ)) := by sorry
