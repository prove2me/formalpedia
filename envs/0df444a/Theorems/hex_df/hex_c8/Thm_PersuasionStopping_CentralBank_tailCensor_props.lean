-- Prove2me | Theorems.hex_df.hex_c8.Thm_PersuasionStopping_CentralBank_tailCensor_props
-- name    : PersuasionStopping.CentralBank.tailCensor_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:46:51.089304+00:00
-- url     : https://prove2.me/theorems/dfc837a8-3654-54de-b4d5-1f4508c63ca1
-- title:
--   Tail-censorship is feasible: binding obedience, no upward surprise, full eventual revelation
-- statement:
--   Consider the central-bank–investor problem on the time space $[0,\bar T]$ with $U(m,t)=e^{-rt}\max\{m,\tfrac12\}$, $V(m,t)=(m-\underline\theta)t$, $r>0$ and $\underline\theta\in[0,1)$. The prior density $\mu$ is continuous and positive on $[0,1]$, with CDF $M$. Let $(\alpha,\beta)$ solve the ODE pair (2) on $[0,T^*]$ with $T^*>0$, $T^*\le\bar T$, $\alpha(T^*)=0$ and $\beta(T^*)=1$, with the regularity of `IsODE2Solution`. Let $g$ be the law of $(\theta,t(\theta))$, where $t(\theta)=\min\{t:\alpha(t)\le\theta\le\beta(t)\}$ is the revelation time of the tail-censorship policy. Then:
--
--   1. the model satisfies the standing assumptions, and $g\in\Delta_{\mu_0}$;
--   2. the (MPS) slack of $g$ vanishes identically, since the posterior-mean marginal of $g$ is the prior;
--   3. the obedience slack of $g$ vanishes at every $t\ge0$ (investor indifference);
--   4. for $0\le t<T^*$ the continuation probability is $P(t)=M(\alpha(t))+1-M(\beta(t))>0$, and the continuation mean equals $\beta(t)$ ("no upward surprise"):
--   $$\int_{\tau>t} m\,g(dm,d\tau)=P(t)\,\beta(t);$$
--   5. nothing continues after $T^*$;
--   6. every support point of $g$ is either $(m,0)$ with $m\in[\alpha(0),\beta(0)]$ or $(\alpha(t),t)$ or $(\beta(t),t)$ with $t\in[0,T^*]$.
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, §5.2 (pp. 18-20, 'no upward surprise' and 'investor indifference') and Appendix D.2 (pp. 47-48)

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

namespace CentralBank

theorem tailCensor_props (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hθ : θlow ∈ Ico (0 : ℝ) 1)
    (hdens : IsRegularDensity dens) (Tstar β0 : ℝ) (hT : 0 < Tstar) (α β : ℝ → ℝ)
    (hsol : IsODE2Solution dens r Tstar β0 α β) (Tbar : ℝ) (hTbar : Tstar ≤ Tbar) :
    (model Tbar r θlow dens).Standing ∧
    (model Tbar r θlow dens).InDeltaMu0 (tailCensor dens α β Tstar) ∧
    (∀ m, (model Tbar r θlow dens).mpsSlack (tailCensor dens α β Tstar) m = 0) ∧
    (∀ t, 0 ≤ t → (model Tbar r θlow dens).slack (tailCensor dens α β Tstar) t = 0) ∧
    (∀ t, 0 ≤ t → t < Tstar →
      (tailCensor dens α β Tstar).real {p : ℝ × ℝ | t < p.2} =
          cdfOf dens (α t) + 1 - cdfOf dens (β t) ∧
        0 < cdfOf dens (α t) + 1 - cdfOf dens (β t) ∧
        ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂(tailCensor dens α β Tstar) =
          (cdfOf dens (α t) + 1 - cdfOf dens (β t)) * β t) ∧
    (∀ t, Tstar ≤ t → (tailCensor dens α β Tstar).real {p : ℝ × ℝ | t < p.2} = 0) ∧
    (∀ p, InSupport (tailCensor dens α β Tstar) p →
      (p.2 = 0 ∧ α 0 ≤ p.1 ∧ p.1 ≤ β 0) ∨
        (p.2 ∈ Icc 0 Tstar ∧ (p.1 = α p.2 ∨ p.1 = β p.2))) := by sorry

end CentralBank

end PersuasionStopping
