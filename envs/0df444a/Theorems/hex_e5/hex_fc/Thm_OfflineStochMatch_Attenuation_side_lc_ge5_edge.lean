-- Prove2me | Theorems.hex_e5.hex_fc.Thm_OfflineStochMatch_Attenuation_side_lc_ge5_edge
-- name    : OfflineStochMatch.Attenuation.side_lc_ge5_edge
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T13:05:36.548485+00:00
-- url     : https://prove2.me/theorems/e5fc7db2-a6cd-5a75-8d09-523469b8a790
-- title:
--   Patience-$n\ge5$ local inequality, per-edge form
-- statement:
--   This is the per-edge ("first-event") form of the patience-$n\ge5$ local inequality `side_lc_ge5`. It is equivalent to that inequality: the Poisson terms have been rewritten with the identity for $\int_0^1e^{-vK}e_n(v\Theta)\,dv$.
--
--   Let $D$ be a finite set of edges, let $n\ge5$ be an integer, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$ and
--
--   $$\kappa_f=\frac{a_f}{1-p_fa_f/2},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{(1-p_fa_f/2)^2}.$$
--
--   Let $K=\sum_f\kappa_f$, $R=\sum_fr_f\kappa_f$, $c^*=\min\{1,(n-1)/R\}$ and $\Theta=c^*R$, and assume $\sum_fp_f\kappa_f+(1-c^*)R\le1$. Write $e_k(z)=\sum_{i<k}z^i/i!$, and
--
--   $$\Psi=\int_0^1e^{-vK}e_n(v\Theta)\,dv,\quad \Psi_1=\int_0^1v\,e^{-vK}e_n(v\Theta)\,dv,\quad \Phi_0=\int_0^1e^{-vK}e_{n-1}(v\Theta)\,dv,\quad \Phi_1=\int_0^1v\,e^{-vK}e_{n-1}(v\Theta)\,dv.$$
--
--   For $D'\subseteq D$ let
--
--   $$V_{n-1}(D')=\int_0^1\sum_{F\subseteq D',\ |F|<n-1}\ \prod_{g\in F}v\,r_ga_g\prod_{g\in D'\setminus F}(1-va_g)\,dv,$$
--
--   the time-averaged probability that the edges of $D'$, each independently failing with probability $vr_ga_g$ and killing with probability $vp_ga_g$, produce no kill and fewer than $n-1$ fails. Then
--
--   $$0\le\sum_{f\in D}r_fa_f\,V_{n-1}(D\setminus\{f\})-\Theta\,\Phi_0+\sum_{f\in D}\Big[(\kappa_f-a_f)\Psi-(\kappa_f-\dot\kappa_f)\big(\Psi_1-c^*r_f\Phi_1\big)\Big].$$
--
--   **Role.** Integrating by parts, $1-(1+K)\Psi+K\Psi_1-\Theta\Phi_1+\Theta\Phi_0=0$. Using this identity, the right-hand side above equals the right-hand side of `side_lc_ge5`, so the two statements are equivalent. In this form each edge $f$ contributes the comparison between $r_fa_fV_{n-1}(D\setminus\{f\})$, a Bernoulli count that excludes the edge itself, and its share $c^*r_f\kappa_f\Phi_0$ of the Poisson term $\Theta\Phi_0$, plus a second-order correction. It has the same shape as the patience-two inequality `side_lc_two`. The individual summands are not all nonnegative: already for $n=5$, a tiny probe edge added to four edges $(0.92,0.17)$ and one edge $(0.81,0.19)$ gives a negative summand.
--
--   **Formalization Note** $R$, $c^*$, $K$ and $\Theta$ are passed as variables together with their defining equations; $c^*$ is written with an `if`.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_ge5_edge {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (n : ℕ)
    (hn : 5 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ (n : ℝ) - 1 then 1 else ((n : ℝ) - 1) / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ (∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
        - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
           - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ)))) := by sorry

end OfflineStochMatch.Attenuation
