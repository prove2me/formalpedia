-- Prove2me | Theorems.hex_fd.hex_14.Thm_ChoresWMMS_gamma_total_cost
-- name    : ChoresWMMS.gamma_total_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:26:30.177254+00:00
-- url     : https://prove2.me/theorems/fd14fef1-a3dd-5e43-9ee4-cff1bd20cbcc
-- title:
--   Claims 7–8: the $\gamma$-labeled items cost at most $W_1+\dots+W_R$
-- statement:
--   This is the bound on the total cost of the $\gamma$-labeled items in the proofs of Claims 7 and 8.
--
--   Let $(N,M,w,v)$ be a canonical instance with items $e_1,\dots,e_m$ sorted by decreasing cost. Group $G_s$ has $n_s$ agents of the $s$-th largest weight $w_s$, $W_s=n_sw_s$, and $L_s=\sum_{j<s}W_j/w_s$ (an integer for canonical instances). Let $1\le R\le k$. Then every agent $a$ satisfies
--   $$v_a\Bigl(\bigcup_{s=1}^{R}\,[L_s+1,\,L_s+n_s]\Bigr)\;\le\;W_1+W_2+\dots+W_R .$$
--
--   In Claim 7, the items labeled $\gamma$ are exactly $\bigcup_{i}[L_i+1,L_i+n_i]$ over the groups $i<r_2$, and the paper concludes: "the total cost of the set of items with label $\gamma$ is less than $\sum_{j<r_2}W_j$". In Claim 8: "Only items in $[1,n_1]\cup\dots\cup[L_{r_{i+1}-1}+1,L_{r_{i+1}-1}+n_{r_{i+1}-1}]$ can be labeled $\gamma$ ... Hence, the total cost of the items with label $\gamma$ ... is at most $W_1+\dots+W_{r_{i+1}-1}$". The bound holds for every cost function of the instance, in particular for every proxy cost that is dominated by a real cost.
--
--   **Formalization Note** The thresholds are given as natural numbers $L(s)$ with `threshold I s = L s` for $1\le s\le R$. The blocks are `itemInterval (L s + 1) (L s + groupSize I s)`. The per-block bound is the platform theorem `ChoresWMMS.gamma_block_cost`. Disjointness of the blocks is not needed for this upper bound.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 14, proof of Claim 7: 'Hence, the total cost of the set of items with label gamma is less than sum_{j<r_2} W_j'; Appendix B.2, p. 31, proof of Claim 8: 'Only items in [1,n_1] u ... u [L_{r_{i+1}-1}+1, L_{r_{i+1}-1}+n_{r_{i+1}-1}] can be labeled gamma. The cost of any item in [L_s+1, L_s+n_s] is at most w_s. Hence, the total cost of the items with label gamma in [1,...,L_{r_{i+1}}] is at most W_1 + ... + W_{r_{i+1}-1}'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem gamma_total_cost {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (R : ℕ) (hR : R ≤ numGroups I) (L : ℕ → ℕ)
    (hL : ∀ s ∈ Icc 1 R, threshold I s = L s) :
    I.cost a ((Icc 1 R).biUnion fun s => itemInterval (m := m) (L s + 1) (L s + groupSize I s)) ≤
      ∑ s ∈ Icc 1 R, groupTotal I s := by sorry

end ChoresWMMS
