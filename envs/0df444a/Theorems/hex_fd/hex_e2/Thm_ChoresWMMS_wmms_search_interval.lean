-- Prove2me | Theorems.hex_fd.hex_e2.Thm_ChoresWMMS_wmms_search_interval
-- name    : ChoresWMMS.wmms_search_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:32:53.560476+00:00
-- url     : https://prove2.me/theorems/fde2a6d0-f44a-5ab9-b0fa-f8885770d543
-- title:
--   $\frac{w_i v_i(M)}{\sum_k w_k}\le\mathrm{WMMS}_i\le\frac{w_i v_i(M)}{\max_k w_k}$, a factor-$n$ bracket
-- statement:
--   A bracketing interval for $\mathrm{WMMS}_i$, within a factor $n$, as used to start the binary search of the dual-approximation PTAS.
--
--   Let $I$ be a valid instance (positive weights, nonnegative costs) with agents $N$, $|N|=n$, and items $M$. Let $i$ be an agent and $j$ an agent of maximum weight. Then
--
--   1. (proportional lower bound)
--   $$
--   \frac{w_i\,v_i(M)}{\sum_{k}w_k}\ \le\ \mathrm{WMMS}_i ;
--   $$
--   2. (all-to-the-heaviest upper bound)
--   $$
--   \mathrm{WMMS}_i\ \le\ \frac{w_i\,v_i(M)}{w_j} ;
--   $$
--   3. the two bounds are within a factor $n$:
--   $$
--   \frac{w_i\,v_i(M)}{w_j}\ \le\ n\cdot\frac{w_i\,v_i(M)}{\sum_k w_k}.
--   $$
--
--   In the scheduling view of Appendix A.2 (jobs $v_i(e)$, machines of speeds $w_k$), these are the classical bounds $\sum_e p_e/\sum_k s_k\le C^*\le\sum_e p_e/\max_k s_k$ on the optimal makespan $C^*$. The PTAS of Hochbaum and Shmoys binary-searches within this interval, and since its length ratio is at most $n$, polynomially many halvings reach the target accuracy.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): WMMS_i as minimum makespan on related machines; binary-search bounds of the dual approximation PTAS of [21] Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_search_interval {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i j : N) (hj : ∀ k, I.w k ≤ I.w j) :
    I.w i * I.cost i univ / ∑ k, I.w k ≤ WMMS I i ∧
    WMMS I i ≤ I.w i * I.cost i univ / I.w j ∧
    I.w i * I.cost i univ / I.w j ≤ (Fintype.card N : ℝ) * (I.w i * I.cost i univ / ∑ k, I.w k) := by sorry

end ChoresWMMS
