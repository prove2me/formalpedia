-- Prove2me | Theorems.hex_e3.hex_96.Thm_EthierKurtz_SMI_canon_growth
-- name    : EthierKurtz.SMI.canon_growth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:30:39.517678+00:00
-- url     : https://prove2.me/theorems/e3965c7f-d1e5-44c5-a0af-30357e99fdf3
-- title:
--   Almost-sure subquadratic growth of the partial sums of a stationary sequence
-- statement:
--   Let $\mu$ satisfy `CanonHyp μ δ` and let $X_n(t)=(n+1)^{-1/2}\sum_{k=1}^{\lfloor (n+1)t\rfloor}x_k$. For each fixed $n$, $\mu$-almost surely
--
--   $$
--   \lim_{t\to\infty}\frac{X_n(t)}{(1+t)^2}=0 .
--   $$
--
--   Equivalently, the partial sums $S_N=x_1+\dots+x_N$ satisfy $S_N/N^2\to0$ almost surely. The statement guarantees that the time-compactified paths $s\mapsto(1-s)^2X_n\big(s/(1-s)\big)$ have a left limit at $s=1$.
-- source:
--   Auxiliary to Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 3, Theorem 3.1

import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canon_growth (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (n : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun t : ℝ≥0 => canonX n t x / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0) := by sorry

end EthierKurtz.SMI
