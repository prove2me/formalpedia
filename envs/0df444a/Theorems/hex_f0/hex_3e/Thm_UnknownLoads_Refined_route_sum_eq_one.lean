-- Prove2me | Theorems.hex_f0.hex_3e.Thm_UnknownLoads_Refined_route_sum_eq_one
-- name    : UnknownLoads.Refined.route_sum_eq_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:35:12.29789+00:00
-- url     : https://prove2.me/theorems/f03e2e0b-d361-5f80-8867-00c99b2c8cec
-- title:
--   Each arriving task is routed to exactly one column: $\sum_{i=1}^{M} r_{ij}(q,\ell)=1$
-- statement:
--   Let $q\in Q=\{q\in[0,1]^{\mathbb N}: q(i+1)\le q(i)\le q(0)=1\}$ be an occupancy state, let $\ell\in\mathbb N$ be a threshold, $\Delta\in\mathbb N$, $h=\ell+\Delta$, and let $u\in[0,1)$ be the value of a selection variable $U_j$. Recall the routing indicators of the coupled construction,
--
--   $$
--   r_{ij}(q,\ell)=\begin{cases}\mathbf 1\{u\in J_i(q,\ell)\} & i-1<\ell,\\ \mathbf 1\{q(\ell)=1,\ u\in J_i(q,h)\} & \ell\le i-1<h,\\ \mathbf 1\{q(h)=1,\ u\in I_i(q)\} & i-1\ge h,\end{cases}
--   $$
--
--   with $I_i(q)=[1-q(i-1),1-q(i))$ and $J_i(q,j)=\big[\tfrac{1-q(i-1)}{1-q(j)},\tfrac{1-q(i)}{1-q(j)}\big)$ if $q(j)<1$, $J_i(q,j)=\emptyset$ if $q(j)=1$.
--
--   If $q(K)=0$ for some $K$ (no pool has $K$ or more tasks), then for every $M\ge K$ with $M\ge \ell+\Delta$,
--
--   $$
--   \sum_{i=1}^{M} r_{ij}(q,\ell)=1 .
--   $$
--
--   This is the statement, made on p. 23 of the source, that for fixed $j$ there is a unique $i$ with $r_{ij}(q,\ell)=1$: every arriving task is dispatched to exactly one column of the occupancy diagram. It is what makes the arrival processes satisfy $\sum_i \mathcal A_n(t,i)=\mathcal N^\lambda_n(t)/n$, which is used in the proofs of Propositions 8 and 9 and Lemma 12.
--
--   **Formalization Note** The routing indicator is the definition `route` of `Def_UnknownLoads_Refined_Construction`; the hypothesis $q(K)=0$ guarantees that the intervals $I_i(q)$, $i\le M$, cover $[0,1)$.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, Section 5.1.1, p. 23 (definition of r_ij and the remark that for fixed j there is a unique i with r_ij = 1)

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction

open MeasureTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem route_sum_eq_one (Δ : ℕ) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (q : ℕ → ℝ)
    (hq : q ∈ OccupancySpace) (ℓ K M : ℕ) (hK : q K = 0) (hKM : K ≤ M) (hℓM : ℓ + Δ ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, route Δ u q ℓ i = 1 := by sorry

end UnknownLoads.Refined
