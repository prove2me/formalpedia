-- Prove2me | Theorems.hex_ec.hex_65.Thm_ExPostPrivacy_laplace_prefix_unique
-- name    : ExPostPrivacy.laplace_prefix_unique
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:33:40.434541+00:00
-- url     : https://prove2.me/theorems/ec65aadd-1b6f-5b24-b00c-dbcedd1ddd5f
-- title:
--   Identifiability of reverse increments from Laplace marginals
-- statement:
--   Two independent reverse-increment processes with matching product Laplace marginals through index n have equal clipped prefix laws. The laws of the differences need not be specified. The nonvanishing characteristic function of the terminal noise permits deconvolution.
-- source:
--   Supporting result for the textbook, based on Ligett et al. https://arxiv.org/pdf/1705.10829 Algorithm 1 and Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix D. The infinite-grid formulation extends the finite construction.

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem laplace_prefix_unique {d : ℕ} (g h : Schedule)
    (μ ν : Measure (Trace d)) (hm : LaplaceMarginals g μ) (hn : LaplaceMarginals h ν)
    (n : ℕ) (he : ∀ i ≤ n, g.t i = h.t i) :
    μ.map (clip n) = ν.map (clip n) := by sorry

end ExPostPrivacy
