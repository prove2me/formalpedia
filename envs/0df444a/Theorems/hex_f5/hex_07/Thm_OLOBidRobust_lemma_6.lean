-- Prove2me | Theorems.hex_f5.hex_07.Thm_OLOBidRobust_lemma_6
-- name    : OLOBidRobust.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:56.767591+00:00
-- url     : https://prove2.me/theorems/f5071566-fd57-5940-8bbc-cd4d08b1a797
-- title:
--   Lemma 6 — 1D Wasserstein identity: ∫₀¹ |F⁻ − G⁻| = ∫ |F − G| for CDFs on ℝ (in [0, ∞])
-- statement:
--   Lemma 6 (1D Wasserstein identity). Let $F,G:\mathbb R\to[0,1]$ be two CDFs with generalized inverses $F^-(u)=\inf\{v\in\mathbb R:F(v)\ge u\}$, $G^-$. Then $\int_0^1|F^-(u)-G^-(u)|\,du=\int_{-\infty}^\infty|F(v)-G(v)|\,dv$, as an equality in $[0,\infty]$.
--
--   Differences from the source:
--   - encoding: two CDFs F, G : ℝ → [0,1] → F = cdf μ, G = cdf ν for probability measures μ, ν on ℝ; reason: every CDF is the CDF of a unique probability measure
--   - generalization: an identity between two integrals (finiteness implicit) → an identity of lintegrals of ENNReal.ofReal |·| in [0, ∞]; reason: when either side is finite it is the real identity; the source states no moment condition, so infinite sides are allowed
--   - encoding: ∫_0^1 → integral over the open interval (0,1); reason: the endpoints are Lebesgue-null; F⁻(0) = −∞ is avoided
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Lemma 6, p. 23 (PDF 25)

import Mathlib
import Definitions.hex_5b.hex_9b.Def_OLOBidRobust_Wasserstein

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Lemma 6 (1D Wasserstein identity), arXiv:2602.12253v2, Appendix A, p. 23 (PDF 25). For two
CDFs `F = cdf μ`, `G = cdf ν` of probability measures on `ℝ` (every CDF on `ℝ` is one) with
generalized inverses `F⁻(u) = inf {v ∈ ℝ | F(v) ≥ u}`:
`∫_0^1 |F⁻(u) − G⁻(u)| du = ∫_{−∞}^{∞} |F(v) − G(v)| dv`, as an identity in `[0, ∞]`. -/
theorem lemma_6 (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal |genInvR (cdf μ) u - genInvR (cdf ν) u| =
      ∫⁻ v, ENNReal.ofReal |cdf μ v - cdf ν v| := by sorry

end OLOBidRobust
