-- Prove2me | Theorems.hex_ff.hex_7d.Thm_MultiunitProphetEVT_prophet_layer_cake
-- name    : MultiunitProphetEVT.prophet_layer_cake
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:50.498357+00:00
-- url     : https://prove2.me/theorems/ff7d133c-1885-581c-820f-c38691800541
-- title:
--   Prophet value as an integral of binomial tail sums: $\mu_{n,k}=\int_0^\infty \mathbb E[\min(k,N(u))]\,du$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ with tail $\bar F(u)=1-F(u)$, and let $1\le k\le n$ (the case $k=0$ is allowed and trivial). Let $\mu_{n,k}=\mathbb E\big[\sum_{j=0}^{k-1}X_{n-j:n}\big]$ be the prophet value of eq. (5), the expected sum of the $k$ largest of $n$ i.i.d. draws from $F$. Then
--
--   $$\mu_{n,k}=\int_0^\infty G_{n,k}\big(\bar F(u)\big)\,du,\qquad G_{n,k}(p)=\sum_{m=0}^{n}\min(k,m)\binom nm p^m(1-p)^{n-m}.$$
--
--   Here $G_{n,k}(p)=\mathbb E[\min(k,N)]$ for $N\sim\mathrm{Bin}(n,p)$. The identity is the layer-cake formula. The sum of the $k$ largest observations equals $\int_0^\infty\min(k,N(u))\,du$, where $N(u)=\#\{i:X_i>u\}\sim\mathrm{Bin}(n,\bar F(u))$.
--
--   This one-dimensional representation of the prophet value is the starting point of its asymptotic analysis in Theorem 6.10. As $n\to\infty$, $n\bar F(U(n)t)$ converges for each fixed $t>0$ and $G_{n,k}$ converges to the Poisson analogue $\mathbb E[\min(k,\mathrm{Poi}(\lambda))]$.
--
--   **Formalization Note.** The identity holds in Lean's convention without any integrability assumption: if $\mu_{n,k}=\infty$, both Bochner integrals are $0$. "Over $\mathbb R_+$" is `μ (Iio 0) = 0`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, eq. (5) (PDF p. 6) and Appendix C.9, proof of Theorem 6.10 (PDF pp. 40-41): µ_{n,k} = E[Σ_{r=1}^k X_{n-r+1:n}] with the order statistics represented through uniform order statistics, i.e. P(X_{n-r+1:n} > u) = P(Bin(n, F̄(u)) ≥ r); summing over r ≤ k gives E[min(k, Bin(n,F̄(u)))], and E[Y] = ∫_0^∞ P(Y > u) du for Y ≥ 0.

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Set

/-- **Layer-cake (binomial) representation of the prophet value.** For a law `μ` over `ℝ₊` and
`k ≤ n`, `µ_{n,k} = ∫_0^∞ E[min(k, N(u))] du`, where `N(u) ~ Bin(n, F̄(u))` counts the
observations above `u`. -/
theorem prophet_layer_cake (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (n k : ℕ) (hkn : k ≤ n) :
    prophetVal μ n k = ∫ u in Ioi 0, ∑ m ∈ Finset.range (n + 1),
      ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * tailF μ u ^ m * (1 - tailF μ u) ^ (n - m) := by
  sorry

end MultiunitProphetEVT
