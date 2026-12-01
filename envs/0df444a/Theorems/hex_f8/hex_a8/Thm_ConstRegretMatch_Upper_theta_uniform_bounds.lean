-- Prove2me | Theorems.hex_f8.hex_a8.Thm_ConstRegretMatch_Upper_theta_uniform_bounds
-- name    : ConstRegretMatch.Upper.theta_uniform_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:50:26.186152+00:00
-- url     : https://prove2.me/theorems/f8a8c79a-d6cf-586c-98fc-79c653b807ff
-- title:
--   pp. 20, 39, 41 — the dual weights satisfy $0\le\theta_i\le\bar\theta$ and $\theta_i\ge\underline\theta>0$ on $\mathcal Q_0$, uniformly in $\lambda$
-- statement:
--   Fix a matching network with matching matrix $M$ ($n$ agent types, $d$ matches) and match values $r>0$. There are constants $\underline\theta>0$ and $\bar\theta\ge0$, depending only on the network and $r$, such that the following holds. Let $\lambda$ be any arrival law ($\lambda_i>0$, $\sum_i\lambda_i=1$) under which the network satisfies general position with optimal solution $(z^*,s^*)$ of (SPP), active matches $\mathcal M_+=\{m:z^*_m>0\}$, under-demanded types $\mathcal Q_+=\{j:s^*_j>0\}$ and over-demanded types $\mathcal Q_0$, and let $\theta$ be the dual vector of (SPP), i.e. the solution of $\theta_j=0$ for $j\in\mathcal Q_+$ and $\sum_i M_{im}\theta_i=r_m$ for $m\in\mathcal M_+$. Then
--
--   $$0\le\theta_i\le\bar\theta\quad\text{for all } i,\qquad\qquad \theta_i\ge\underline\theta\quad\text{for all } i\in\mathcal Q_0 .$$
--
--   The paper uses $\underline\theta=\min_{i\in\mathcal Q_0}\theta_i$ and $\bar\theta=\max_i\theta_i$ as constants that do not depend on $\epsilon$; this theorem makes that uniformity explicit: both bounds hold simultaneously for every arrival law in general position. The upper bound comes from $\theta=\sum_{m\in\mathcal M_+}r_m y^m$ and the entrywise bound on $\mathcal B^{-1}$; the lower bound holds because $\theta$ depends on $\lambda$ only through the finitely many possible pairs $(\mathcal M_+,\mathcal Q_+)$.
--
--   **Formalization Note** General position is the hypothesis `IsGP N r lam z s` on an explicit pair $(z,s)$, and $\theta$ is any solution of `IsSPPDual N r z s θ` (unique under GP).
-- source:
--   Kerimov, Ashlagi, Gurvich, Dynamic Matching: Characterizing and Achieving Constant Regret, SSRN 3824407 (version of Apr 15, 2023): §4.2 p. 20 (theta_i := (sum_{m in M+} r_m y^m)_i >= 0, theta_i > 0 on Q0); App. B.1 p. 39 ("theta := min_{i in Q0} theta_i > 0", used as a constant not depending on epsilon); App. B.1 p. 41 ("bar theta := max_i theta_i > 0").

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP

namespace ConstRegretMatch.Upper

/-- §4.2 and App. B.1, pp. 20, 39, 41: the dual weights are bounded above and, on the over-demanded
types, bounded away from zero by constants depending only on the network and `r` (not on `λ`). -/
theorem theta_uniform_bounds {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (hr : IsMatchValues r) :
    ∃ θlo : ℝ, 0 < θlo ∧ ∃ θhi : ℝ, 0 ≤ θhi ∧
      ∀ (lam : Fin n → ℝ), IsArrivalRates lam →
      ∀ (z : Fin d → ℝ) (s : Fin n → ℝ), IsGP N r lam z s →
      ∀ θ : Fin n → ℝ, IsSPPDual N r z s θ →
        (∀ i, 0 ≤ θ i ∧ θ i ≤ θhi) ∧ ∀ i ∈ Qzero s, θlo ≤ θ i := by sorry

end ConstRegretMatch.Upper
