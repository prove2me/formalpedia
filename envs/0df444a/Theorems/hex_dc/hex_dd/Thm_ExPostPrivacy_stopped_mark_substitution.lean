-- Prove2me | Theorems.hex_dc.hex_dd.Thm_ExPostPrivacy_stopped_mark_substitution
-- name    : ExPostPrivacy.stopped_mark_substitution
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:36:23.595722+00:00
-- url     : https://prove2.me/theorems/dcddc77e-8ed6-5b74-aa0d-986d2b64494e
-- title:
--   Substitution of a fresh mark at a bounded stop
-- statement:
--   Let a jointly measurable process with almost surely continuous paths be stopped in $[0,1]$. Suppose that on every stopped event restricted to $\{\tau\le t\}$ for $t<1$, a measurable mark has the product identity with a fixed probability law. For any measurable function of the stop, stopped value and mark that ignores the mark at time one, its law on every stopped event is the integral of the law obtained by sampling a fresh mark. The fresh mark is represented on the original probability space and integrated in a separate variable.
-- source:
--   General measure-theoretic supporting lemma for the conditional restart in Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix B, Corollary B.4.

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem stopped_mark_substitution {d : ℕ} {Ω U V : Type}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) (hp : IsProbabilityMeasure μ)
    (X : ℝ≥0 → Ω → Vec d) (hm : Measurable (Function.uncurry X))
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w)) (τ : Ω → ℝ≥0) (ht : bridgeStop X τ)
    (R Z : Ω → U) (hr : Measurable R) (hz : Measurable Z)
    (hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set U, MeasurableSet S →
      μ ((E ∩ {w | τ w ≤ t}) ∩ (R ⁻¹' S)) = μ (E ∩ {w | τ w ≤ t}) * μ.map Z S)
    (F : ℝ≥0 × Vec d × U → V) (hf : Measurable F)
    (h1 : ∀ x z z', F (1,x,z) = F (1,x,z')) :
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set V, MeasurableSet S →
      μ (E ∩ ((fun w => F (τ w,X (τ w) w,R w)) ⁻¹' S)) =
        ∫⁻ w in E, μ ((fun v => F (τ w,X (τ w) w,Z v)) ⁻¹' S) ∂μ := by sorry

end ExPostPrivacy
