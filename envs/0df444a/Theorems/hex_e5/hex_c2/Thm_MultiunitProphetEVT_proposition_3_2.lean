-- Prove2me | Theorems.hex_e5.hex_c2.Thm_MultiunitProphetEVT_proposition_3_2
-- name    : MultiunitProphetEVT.proposition_3_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:40.526983+00:00
-- url     : https://prove2.me/theorems/e5c2ba17-38e5-5cc4-a2f8-91e131220541
-- title:
--   Proposition 3.2 — $|ACR_k(F)-(1-\frac{\gamma(1-\gamma)}2\frac{\log k}k)|\le M/k$ (corrected: non-degenerate extreme value condition)
-- statement:
--   Suppose $\gamma\in(0,1)$ in Theorem 3.1 ($F$ over $\mathbb R_+$, $F\in D_\gamma$). Then there is $M\in\mathbb R$ with
--   $$\Big|ACR_k(F)-\Big(1-\frac{\gamma(1-\gamma)}2\,\frac{\log k}k\Big)\Big|\le\frac Mk\qquad\text{for every }k\ge1.$$
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - encoding: ACR_k(F) as a number → every L with V^dp(n,k)/µ_{n,k} → L; reason: ACR_k(F) is defined as that limit (p. 6); Theorem 3.1 gives its existence, so the two readings agree
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 3.2, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Proposition 3.2** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Proposition 3.2, p. 7 (PDF 7)). Suppose `γ ∈ (0, 1)` in
Theorem 3.1. Then there is a constant `M ∈ ℝ` with
`|ACR_k(F) − (1 − γ(1 − γ)/2 · (log k)/k)| ≤ M/k` for every `k ≥ 1`.

**Formalization Note.** The hypotheses are those of Theorem 3.1 with `γ ∈ (0, 1)` (finite mean is
implied). `ACR_k(F)` is the limit of `V^dp(n, k)/µ_{n,k}`: the bound is asserted for every `L` that
is that limit (Theorem 3.1 gives its existence). `M` is chosen after `F` (it depends on `γ` only
through `ACR_k(F)`). `log` is the natural logarithm. -/
theorem proposition_3_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℝ,
      Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop (nhds L) →
      |L - (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ M / k := by sorry

end MultiunitProphetEVT
