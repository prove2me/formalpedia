-- Prove2me | Theorems.hex_e7.hex_54.Thm_IdentityTesting39_ExactRadius_res_witness
-- name    : IdentityTesting39.ExactRadius.res_witness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:31:36.646956+00:00
-- url     : https://prove2.me/theorems/e7548988-f1be-4b82-8e27-91c530b4e2b5
-- title:
--   Reservoir reduction: a collapsed deficit witness at the identical radius
-- statement:
--   Let $q$ be a probability vector on a finite label set $\iota$ with every atom $q_i<1/8$, let $0<\varepsilon\le 1/256$ and $n\ge 0$. Suppose $(r_i,w_i,e_i,d_i)_{i\in\iota}$ is a feasible point of the all-coordinate program: each tuple is the scalar moment tuple of a law on $[0,1]$ relative to $q_i$, $r_i\ge0$, $\sum_i r_i=1$ and $\sum_i d_i\ge\varepsilon$, and its objective satisfies
--
--   $$\max\Bigl\{n\sum_i T_{q_i}(r_i),\ n^2\sum_i\Phi_{q_i}(w_i)\Bigr\}\le j.$$
--
--   Then there is a set $R\subseteq\iota$ of labels with
--
--   $$\tfrac14\le q(R)<\tfrac38$$
--
--   such that, for the collapsed reference $Q$ that merges $R$ into one head label of mass $Q_0=q(R)$ and keeps every other label, the head-deleted deficit program $J_n^-(Q,\varepsilon)$ has a feasible point (tail deficits summing to at least $\varepsilon$, head carrying only its mean) whose objective is at most $256j$.
--
--   This is the exact reservoir reduction of §7: it transfers a small all-coordinate witness to a large-atom deficit witness at the identical radius, losing only a constant factor in both costs.
--
--   **Formalization Note** The collapsed label type is `Option {i // i ∉ R}` with `none` the head.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §7 (printed pp.10–11, PDF pp.11–12), construction of R, the unbiased local laws, display (13) and the bound 256j

import Definitions.hex_7c.hex_7c.Def_IdentityTesting39_ExactRadius_Reservoir

open scoped BigOperators

namespace IdentityTesting39.ExactRadius

/-- §7, printed pp.10–11 / PDF pp.11–12: the reservoir witness and display (13). -/
theorem res_witness {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (ε n j : ℝ) (x : MomentFamily ι)
    (hq : ProbabilityVector q) (hε : 0 < ε)
    (hdiff : ∀ i, q i < 1/8) (hsmall : ε ≤ 1/256) (hn : 0 ≤ n)
    (hx : x ∈ feasibleMoments q ε .all) (hcost : objective q .all n x ≤ j) :
    ∃ R : Finset ι,
      1/4 ≤ ∑ i ∈ R, q i ∧ (∑ i ∈ R, q i) < 3/8 ∧
      ∃ y ∈ feasibleMoments (collapsedReference q R) ε (.deficit none),
        objective (collapsedReference q R) (.deficit none) n y ≤ 256*j := by sorry

end IdentityTesting39.ExactRadius
