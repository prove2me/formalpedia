-- Prove2me | Theorems.hex_e3.hex_a5.Thm_UpperTheory_schwartz_integral_dominated
-- name    : UpperTheory.schwartz_integral_dominated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:03.11735+00:00
-- url     : https://prove2.me/theorems/e3a58a78-4a8f-5991-8480-45f02a9cfe74
-- title:
--   Upper Theory: schwartz integral dominated
-- statement:
--   The Upper Theory construction uses the schwartz integral dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SchwartzIntegralDominated.lean#L8-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SchwartzIntegralDominated.lean#L8-L89

import Mathlib
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_9d.hex_fc.Def_Development_AutomorphicArithmetic_DivisorFrames_SchwartzIntegralDominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory.SchwClm

theorem UpperTheory.schwartz_integral_dominated :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        {Ω : Type} [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω)
        (G : Ω → SchwartzMap V ℂ), Continuous G →
        (∀ a n : ℕ, ∃ w : Ω → ℝ, Integrable w μ ∧ ∀ x, SchwartzMap.seminorm ℂ a n (G x) ≤ w x) →
        ∀ S : SchwartzMap V ℂ, (∀ y, S y = ∫ x, G x y ∂μ) →
        ∀ l : SchwartzMap V ℂ →L[ℂ] ℂ, Integrable (fun x => l (G x)) μ ∧ l S = ∫ x, l (G x) ∂μ := by sorry
