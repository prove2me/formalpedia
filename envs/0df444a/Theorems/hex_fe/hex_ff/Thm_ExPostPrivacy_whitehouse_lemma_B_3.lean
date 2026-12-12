-- Prove2me | Theorems.hex_fe.hex_ff.Thm_ExPostPrivacy_whitehouse_lemma_B_3
-- name    : ExPostPrivacy.whitehouse_lemma_B_3
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:54:52.821793+00:00
-- url     : https://prove2.me/theorems/feffa532-9033-5d29-9e7c-4a9bd68e2c6e
-- title:
--   Whitehouse Lemma B.3 — The independent residual bridge
-- statement:
--   At a bridge stopping time $\tau<1$ almost surely, remove the line between $X_\tau$ and the endpoint from the path at $\tau+(1-\tau)u$ and divide by $\sqrt{1-\tau}$. This gives a unit zero bridge independent of stopped information.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma B.3, pp. 16–18, corrected time and amplitude scaling

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_lemma_B_3 {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ)
    (τ : Ω → ℝ≥0) (ht : bridgeStop (pinned 1 A b B) τ) (hlt : ∀ᵐ w ∂μ, τ w < 1) :
    let X := pinned 1 A b B
    let Z := pinned 1 (fun _ => 0) 0 B
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set (UnitArc d), MeasurableSet S →
      μ (E ∩ (residualArc X τ b ⁻¹' S)) = μ E * (segmentLaw μ 1 Z) S := by sorry

end ExPostPrivacy
