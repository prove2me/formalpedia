-- Prove2me | Theorems.hex_ea.hex_48.Thm_ChoresWMMS_gamma_block_cost
-- name    : ChoresWMMS.gamma_block_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:16:43.457729+00:00
-- url     : https://prove2.me/theorems/ea48d58e-550b-5f3b-8ac0-b29d3403c310
-- title:
--   Claims 7–8: $v_a([L_s+1,L_s+n_s])\le W_s$ for every agent (the $\gamma$-blocks)
-- statement:
--   This is the cost bound for the $\gamma$-labeled blocks in the proofs of Claims 7 and 8 (Section 4.2 and Appendix B.2).
--
--   Let $(N,M,w,v)$ be a canonical instance with items $e_1,\dots,e_m$ sorted by decreasing cost. Group $G_s$ consists of the $n_s$ agents of the $s$-th largest weight $w_s$, with total weight $W_s=n_sw_s$, and $L_s=\sum_{j<s}W_j/w_s$ (an integer for canonical instances). Fix any agent $a$ and a group index $1\le s\le k$. Then:
--
--   1. every set $S$ of items whose indices all exceed $L_s$ has cost $v_a(S)\le |S|\cdot w_s$;
--   2. the block $[L_s+1,\,L_s+n_s]$ contains at most $n_s$ items;
--   3. consequently
--   $$v_a\bigl([L_s+1,\,L_s+n_s]\bigr)\;\le\;W_s .$$
--
--   This is the step "by Claim 1, each item in $[L_i+1,L_i+n_i]$ has a cost at most $w_i$, and therefore the total cost of $[L_i+1,L_i+n_i]$ does not exceed $W_i$" in Claim 7. It is also the step "the cost of any item in $[L_s+1,L_s+n_s]$ is at most $w_s$" in Claim 8. Summed over the (disjoint) blocks, it bounds the total cost of the $\gamma$-labeled items by $W_1+\dots+W_{r-1}$.
--
--   **Formalization Note** The block is `itemInterval (L + 1) (L + groupSize I s)` with $L$ a natural number equal to `threshold I s`. If there are fewer than $L_s+n_s$ items, the block is truncated at $m$. The bound is derived from the platform theorem `ChoresWMMS.claim_1`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 14, proof of Claim 7: 'By Claim 1, each item in the set [L_i + 1, L_i + n_i] has a cost at most w_i, and therefore the total cost of [L_i + 1, L_i + n_i] does not exceed W_i'; Appendix B.2, p. 31, proof of Claim 8: 'The cost of any item in [L_s + 1, L_s + n_s] is at most w_s'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem gamma_block_cost {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : Fin n) (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ numGroups I) (L : ℕ)
    (hL : threshold I s = L) :
    (∀ S : Finset (Fin m), (∀ e ∈ S, L < e.val + 1) → I.cost a S ≤ S.card * groupWeight I s) ∧
    (itemInterval (m := m) (L + 1) (L + groupSize I s)).card ≤ groupSize I s ∧
    I.cost a (itemInterval (m := m) (L + 1) (L + groupSize I s)) ≤ groupTotal I s := by sorry

end ChoresWMMS
