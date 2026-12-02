-- Prove2me | Theorems.hex_f4.hex_52.Thm_OfflineStochMatch_Attenuation_side_lc_two_moments
-- name    : OfflineStochMatch.Attenuation.side_lc_two_moments
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:27.260253+00:00
-- url     : https://prove2.me/theorems/f452b85c-71b0-55f5-b3cb-2c0417c6a306
-- title:
--   Patience-two local inequality with products replaced by exponential moment bounds
-- statement:
--   This is a product-free strengthening of the patience-two local inequality `side_lc_two`. Every product $\prod_g(1-x_g)$ there is replaced by its upper bound $\exp\big(-\sum_{k=1}^{6}\sum_gx_g^k/k\big)$.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$, and
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2}.$$
--
--   Let $K=\sum_f\kappa_f$, $R=\sum_fr_f\kappa_f$, $c=\min\{1,1/R\}$ and $\Theta=cR$, and assume $\sum_fp_f\kappa_f+(1-c)R\le1$. For a finite set $E$ of edges and $v\in[0,1]$, write
--
--   $$U_E(v)=\exp\Big(-\sum_{k=1}^{6}\frac{1}{k}\sum_{g\in E}(va_g)^k\Big).$$
--
--   Then
--
--   $$
--   \begin{aligned}
--   0\le{}&1-U_D(1)-\sum_{f\in D}p_fa_f\int_0^1U_{D\setminus\{f\}}(v)\,dv-\Theta\int_0^1e^{-vK}\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Role.** Since $\log(1-x)\le-\sum_{k\le6}x^k/k$ on $[0,1)$, we have $\prod_{g\in E}(1-va_g)\le U_E(v)$. Hence this inequality implies `side_lc_two`. It involves only power sums of the $a_g$ and explicit exponential integrals, with no Bernoulli products. The bound is exact to second order in the limit of many small edges. Numerically, the smallest value of the right-hand side divided by $\sum a_f^2$ is about $0.0045$, attained in that limit; with truncation at degree $4$ instead of $6$ the inequality fails.
--
--   **Formalization Note** $R$, $c$, $K$ and $\Theta$ are passed as variables together with their defining equations, and the inner sums are written as $\sum_{k<6}(\sum_g x_g^{k+1})/(k+1)$.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_moments {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D.erase f, (v * a g) ^ (k + 1)) / (k + 1)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
