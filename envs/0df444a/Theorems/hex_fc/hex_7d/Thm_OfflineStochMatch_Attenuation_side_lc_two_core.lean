-- Prove2me | Theorems.hex_fc.hex_7d.Thm_OfflineStochMatch_Attenuation_side_lc_two_core
-- name    : OfflineStochMatch.Attenuation.side_lc_two_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:30:30.579326+00:00
-- url     : https://prove2.me/theorems/fc7d8a2b-74f4-512d-b6b3-e7e57073e2ee
-- title:
--   Patience-two local inequality, core range $R\le 3/2$
-- statement:
--   This is the patience-two local inequality `side_lc_two`, restricted to the core range of fail mass $R\le 3/2$.
--
--   Let $D$ be a finite set of edges, and for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$ and
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2}.$$
--
--   Let $K=\sum_{f\in D}\kappa_f$ and $R=\sum_{f\in D}r_f\kappa_f$. Let $c=\min\{1,1/R\}$ (that is, $c=1$ if $R\le1$ and $c=1/R$ otherwise) and $\Theta=cR$. Assume the budget condition $\sum_{f\in D}p_f\kappa_f+(1-c)R\le1$ and $R\le 3/2$. Then
--
--   $$
--   \begin{aligned}
--   0\le{}&1-\prod_{g\in D}(1-a_g)-\sum_{f\in D}p_fa_f\int_0^1\prod_{g\in D\setminus\{f\}}(1-va_g)\,dv-\Theta\int_0^1e^{-vK}\,dv\\
--   &+\sum_{f\in D}\Big[(\kappa_f-a_f)\int_0^1e^{-vK}(1+v\Theta)\,dv-(\kappa_f-\dot\kappa_f)\Big(\int_0^1v\,e^{-vK}(1+v\Theta)\,dv-c\,r_f\int_0^1v\,e^{-vK}\,dv\Big)\Big].
--   \end{aligned}
--   $$
--
--   **Interpretation.** Let each edge $g$ independently carry an event at a uniform time in $[0,1]$ with probability $a_g$; the event is a *kill* with probability $p_g$ and a *fail* otherwise. The first line, without its last term, is the probability that the first event is a fail. The term $\Theta\int_0^1e^{-vK}dv$ is the same probability for a Poisson process with total rate $K$ and fail rate $\Theta$. The bracketed sum consists of explicit second-order corrections.
--
--   **Role.** Together with `side_lc_two_mid` ($3/2\le R\le9/5$) and `side_lc_two_cb` ($R\ge 9/5$), this gives `side_lc_two`. This range contains the tight regime: at $R\le1$ the inequality is sharp to second order in the limit of many small edges. A possible route (numerical so far) is a symmetrisation inequality for $R\le1$: replacing all edges by copies of their mean in the coordinates $(\kappa_f,p_f\kappa_f)$ lowers the right-hand side. For $1<R\le 3/2$, proportionally thinning the fail masses lowers it until $R=1$.
--
--   **Formalization Note** $R$, $c$, $K$ and $\Theta$ are passed as variables together with their defining equations.
-- source:
--   Own derivation; part of the Dynkin (sub-solution) argument completing the bound (9) on the one-sided relaxed probability in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_core {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ 1 - ∏ g ∈ D, (1 - a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
