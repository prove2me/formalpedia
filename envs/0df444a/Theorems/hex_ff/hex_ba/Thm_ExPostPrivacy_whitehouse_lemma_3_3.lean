-- Prove2me | Theorems.hex_ff.hex_ba.Thm_ExPostPrivacy_whitehouse_lemma_3_3
-- name    : ExPostPrivacy.whitehouse_lemma_3_3
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:56:52.017632+00:00
-- url     : https://prove2.me/theorems/ffba356c-a5a9-555e-bf18-dbf4830306e5
-- title:
--   Whitehouse Lemma 3.3 — The terminal Gaussian ratio
-- statement:
--   For every deterministic prefix length and each causal finite stop, the laws for the two means are mutually absolutely continuous. The density ratio is the ratio of Gaussian densities at the selected time and final value.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma 3.3, p. 6, and Proposition B.1

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_lemma_3_3 {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (a b : Vec d) :
    Relative (stopped T B μ s a) (stopped T B μ s b) T a b ∧
    ∀ n, let P := (sequenceLaw T B μ a).map (clip n)
         let Q := (sequenceLaw T B μ b).map (clip n)
         P ≪ Q ∧ Q ≪ P ∧ ∀ᵐ y ∂P, P.rnDeriv Q y = ENNReal.ofReal
           (normalAt a (T.time n y) (y n) / normalAt b (T.time n y) (y n)) := by sorry

end ExPostPrivacy
