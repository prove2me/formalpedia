-- Prove2me | Theorems.hex_f3.hex_13.Thm_PochetWolsey_BacklogStartup_joint_feasible_lifts
-- name    : PochetWolsey.BacklogStartup.joint_feasible_lifts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:58:36.731719+00:00
-- url     : https://prove2.me/theorems/f313d0fd-fff9-4f4d-8631-dcf36ed59fe7
-- title:
--   Joint backlog/start-up model: $X(y_0,d,M)\subseteq\operatorname{proj} Q(y_0,d)$
-- statement:
--   **Validity of the joint extended formulation.**
--
--   Fix a horizon $n$, a binary initial setup state $y_0\in\{0,1\}$, nonnegative demands $d_1,\dots,d_n$ and a constant $M$. Let $X(y_0,d,M)$ be the original mixed-integer feasible set of the joint backlogging/start-up model (production $x_t\ge0$, stocks $s_0,\dots,s_n\ge0$, backlogs $r_0=0,r_1,\dots,r_n\ge0$, binary setups $y_t$, start-ups $z_t$, switch-offs $w_{t-1}$ with $z_t-w_{t-1}=y_t-y_{t-1}$, $z_t\le y_t$, the balance equations
--   $$s_{t-1}-r_{t-1}+x_t=d_t+s_t-r_t,$$
--   and $x_t\le My_t$). Let $Q(y_0,d)$ be the displayed extended formulation, with fraction variables $\alpha_t,\beta_t\ge0$ satisfying $\alpha_t+y_t+\beta_t=1$ when $d_t>0$, $\beta_t\le\beta_{t+1}+z_{t+1}$ for $1\le t<n$, and the interval inequalities
--   $$s_{t-1}\ \ge\ \sum_{u=t}^{k} d_u\Big(\alpha_u-\sum_{j=t}^{u-1} w_j\Big),\qquad r_t\ \ge\ \sum_{u=k}^{t} d_u\Big(\beta_u-\sum_{j=u+1}^{t} z_j\Big).$$
--
--   **Statement.** Every point $p\in X(y_0,d,M)$ extends to a point of $Q(y_0,d)$: there exist fraction vectors $\alpha,\beta$ such that $(p,\alpha,\beta)\in Q(y_0,d)$. In other words $X(y_0,d,M)\subseteq \operatorname{proj}\,Q(y_0,d)$.
--
--   This is the validity half of Theorem 10.22: the linear program over $Q$ is a relaxation of the mixed-integer program, so its optimal value is at most the integer optimum.
--
--   **Formalization Note** The projection is the existential set `JointProjection`; coordinates use the one-based accessors of the mission's definition file.
-- source:
--   Pochet & Wolsey, Production Planning by Mixed Integer Programming, Springer 2006, https://doi.org/10.1007/0-387-33477-7, Chapter 10, Section 10.6, pp. 330-331 (original formulation of WW-U-B,SC and its displayed extended formulation; ingredient of Theorem 10.22)

import Mathlib
import Definitions.hex_82.hex_4d.Def_PochetWolsey_BacklogStartup_JointModel

namespace PochetWolsey.BacklogStartup

theorem joint_feasible_lifts {n : ℕ} (y0 : ℝ) (hy0 : y0 = 0 ∨ y0 = 1) (d : Fin n → ℝ)
    (hd : ∀ t, 0 ≤ d t) (M : ℝ) (p : JointPoint n) (hp : p ∈ JointFeasible y0 d M) :
    p ∈ JointProjection y0 d := by sorry

end PochetWolsey.BacklogStartup
