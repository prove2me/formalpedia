-- Prove2me | Theorems.hex_f3.hex_ff.Thm_ChoresWMMS_wmms_split_bounds
-- name    : ChoresWMMS.wmms_split_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:12:10.079414+00:00
-- url     : https://prove2.me/theorems/f3ff8761-14a0-51b8-8ea0-eb44cf445e2d
-- title:
--   Splitting the chores: $\max\{\mathrm{WMMS}_i(M),\mathrm{WMMS}_i(M')\}\le\mathrm{WMMS}_i(M\sqcup M')\le\mathrm{WMMS}_i(M)+\mathrm{WMMS}_i(M')$
-- statement:
--   The analysis of Algorithm 1 (Section 4) and of the lower-bound instances (Section 5) repeatedly splits the item set into blocks, such as $M=M_1\cup\cdots\cup M_k$ and $M_i=M^1_i\cup M^2_i$ in the proof of Theorem 4 (p. 16), and reasons about the costs of each block separately. This lemma relates an agent's WMMS for the whole item set to her WMMS for two complementary blocks.
--
--   Let $I=(N,M\sqcup M',w,v)$ have positive weights, and let agent $a_i$ have nonnegative costs. Write $I|_M$ and $I|_{M'}$ for the instances with the same agents and weights restricted to the items of $M$ and of $M'$. Then
--   $$
--   \max\{\mathrm{WMMS}_i(I|_M),\,\mathrm{WMMS}_i(I|_{M'})\}\ \le\ \mathrm{WMMS}_i(I)\ \le\ \mathrm{WMMS}_i(I|_M)+\mathrm{WMMS}_i(I|_{M'}).
--   $$
--
--   The left inequality says that more chores never decrease the maximin share. The right one says that the share is subadditive: combining optimal partitions of the two blocks bundle-wise yields a partition of the union whose unfairness ratio is at most the sum.
--
--   **Formalization Note** The disjoint union is the Lean sum type `M ⊕ M'`. The left inequality is obtained from the platform theorem `ChoresWMMS.wmms_item_monotone`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.1 (WMMS definition), p. 5; Section 5.1, proof of Theorem 4 (item blocks M = M_1 u ... u M_k, M_i = M^1_i u M^2_i), p. 16.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_split_bounds {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : Instance N (M ⊕ M'))
    (hpos : ∀ j, 0 < I.w j) (i : N) (hnn : ∀ e, 0 ≤ I.v i e) :
    max (WMMS (⟨I.w, fun k e => I.v k (Sum.inl e)⟩ : Instance N M) i)
        (WMMS (⟨I.w, fun k e => I.v k (Sum.inr e)⟩ : Instance N M') i)
      ≤ WMMS I i ∧
    WMMS I i ≤ WMMS (⟨I.w, fun k e => I.v k (Sum.inl e)⟩ : Instance N M) i +
        WMMS (⟨I.w, fun k e => I.v k (Sum.inr e)⟩ : Instance N M') i := by sorry

end ChoresWMMS
