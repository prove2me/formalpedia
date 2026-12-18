-- Prove2me | Theorems.hex_fd.hex_41.Thm_PersuasionStopping_Binary_fL_props
-- name    : PersuasionStopping.Binary.fL_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:47:37.769786+00:00
-- url     : https://prove2.me/theorems/fd41bb85-5932-5eab-9e87-1a6f1764d53a
-- title:
--   Belief-time distribution of Suspense$^{t_1}$-$\ell^{t_2}$: feasibility, continuation beliefs, slack, support and value
-- statement:
--   Consider the binary environment of the source (§3.1): states $L,R$, belief $\mu=P(R)$, prior $\mu_0\in(0,\tfrac12)$, and agent utility $U(\mu,t)=\max\{\mu,1-\mu\}-t$. The principal earns $v_\ell+h_\ell(t)$ from action $\ell$ and $v_r+h_r(t)$ from action $r$, where $h_\ell$ is continuous on $[0,\infty)$. Let $0\le t_1<t_2$, $t_1<\mu_0$, $t_2\le \mu^{*-1}_{t_1}(1)=t_1+\log\frac{2\mu_0-t_1}{\mu_0}$ and $t_2\le\bar T$. Write $c=2\mu_0-t_1$ and $\mu^*_{t_1}(t)=\frac{\mu_0}{c}e^{t-t_1}$.
--
--   Let $f^\ell_{t_1,t_2}$ be the belief-time distribution of the Suspense$^{t_1}$-$\ell^{t_2}$ strategy. It has an atom of mass $1-c$ at $(\delta_L,t_1)$, density $c\,e^{t_1-t}$ on $\{\delta_L\}\times(t_1,t_2)$, and an atom of mass $c\,e^{t_1-t_2}$ at $(\mu^*_{t_1}(t_2),t_2)$. Then:
--
--   1. $f^\ell_{t_1,t_2}$ is feasible for (R): it lies in $\Delta_{\mu_0}$ and satisfies (OC-C);
--   2. the unnormalized continuation belief equals the prior vector for $t<t_1$, equals $(L\mapsto c\,e^{t_1-t}-\mu_0,\ R\mapsto\mu_0)$ for $t_1\le t<t_2$, and equals $0$ for $t\ge t_2$;
--   3. the obedience slack equals $t$ on $[0,t_1)$ and $0$ for $t\ge t_1$;
--   4. every support point is either $(\delta_L,t)$ with $t\in[t_1,t_2]$ or $(\mu^*_{t_1}(t_2),t_2)$;
--   5. the principal's expected payoff is
--   $$\int V\,df^\ell_{t_1,t_2}=(1-c)(v_\ell+h_\ell(t_1))+c\Big(\int_{t_1}^{t_2}e^{t_1-s}(v_\ell+h_\ell(s))\,ds+e^{t_1-t_2}(v_r+h_r(t_2))\Big).$$
--
--   These are the computations on which both directions of Theorem 2 (optimality of Suspense-$\ell$) rest.
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, §3.2 (pp. 10-11) and Appendix C.1 (pp. 36-37): the joint distribution of the Suspense^{t1}-l^{t2} strategy

import Mathlib
import Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

namespace Binary

theorem fL_props (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr : ℝ → ℝ) (hμ0 : 0 < μ0) (hμ1 : μ0 < 1 / 2)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 ≤ muStarInv μ0 t1)
    (hT : t2 ≤ Tbar) (hlc : ContinuousOn hl (Ici 0)) :
    (model Tbar μ0 vl vr hl hr).FeasibleR (fL μ0 t1 t2) ∧
    (∀ t, t < t1 → contBelief (fL μ0 t1 t2) t = bvec μ0) ∧
    (∀ t, t1 ≤ t → t < t2 →
      contBelief (fL μ0 t1 t2) t = fun b => if b then μ0 else (2 * μ0 - t1) * exp (t1 - t) - μ0) ∧
    (∀ t, t2 ≤ t → contBelief (fL μ0 t1 t2) t = 0) ∧
    (∀ t, 0 ≤ t → t < t1 → (model Tbar μ0 vl vr hl hr).slack (fL μ0 t1 t2) t = t) ∧
    (∀ t, t1 ≤ t → (model Tbar μ0 vl vr hl hr).slack (fL μ0 t1 t2) t = 0) ∧
    (∀ p, InSupport (fL μ0 t1 t2) p →
      (p.1 = bvec 0 ∧ p.2 ∈ Icc t1 t2) ∨ p = (bvec (muStar μ0 t1 t2), t2)) ∧
    ∫ p, (model Tbar μ0 vl vr hl hr).V p.1 p.2 ∂(fL μ0 t1 t2) =
      (1 - (2 * μ0 - t1)) * (vl + hl t1) +
        (2 * μ0 - t1) * ((∫ s in t1..t2, exp (t1 - s) * (vl + hl s)) +
          exp (t1 - t2) * (vr + hr t2)) := by sorry

end Binary

end PersuasionStopping
