-- Prove2me | Theorems.hex_e9.hex_76.Thm_ChoresWMMS_delegating_groups_ordering
-- name    : ChoresWMMS.delegating_groups_ordering
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:13:41.877522+00:00
-- url     : https://prove2.me/theorems/e9761310-b6b5-5b54-ad11-e8d7d67aad17
-- title:
--   Ordering property of $N^*$: $d_{r_i}<d_{r_j}$, $f_{r_i}<f_{r_j}$ for any $d,f$
-- statement:
--   This is the combinatorial content of the sentence "The construction implies the following ordering property" before Claim 4 (Section 4.1, p. 10). Unlike Claim 4, it holds for arbitrary integer sequences $d$ and $f$.
--
--   Recall the construction of the delegating set $N^*$. Start from $N^*=\{a_1\}$, and for $i=2,\dots,k$:
--
--   1. add $a_i$ if $f_i>\max_{j\in N^*}f_j$;
--   2. remove every $a_x\in N^*$ for which some $a_y\in N^*$ with $x<y$ has $d_x\ge d_y$.
--
--   Write the result as $N^*=\{a_{r_1},\dots,a_{r_t}\}$, listed in the order the routine produces. Then for arbitrary sequences $d=(d_i)_{i\ge1}$ and $f=(f_i)_{i\ge1}$ of natural numbers and any $k$, whenever an index $x$ appears before an index $y$ in the list,
--
--   $$
--   x<y,\qquad d_x<d_y,\qquad f_x<f_y .
--   $$
--
--   In particular,
--   $$
--   d_{r_i}<d_{r_j}\quad\text{and}\quad f_{r_i}<f_{r_j}\qquad\text{for all } t\ge j>i>0 .
--   $$
--
--   Claim 4 is the special case in which $d_i$ is the last item index of $a_i$ whose cost exceeds $w_i$ and $f_i$ is the exit round of the last agent of group $G_i$. Isolating this purely order-theoretic fact shows that Claim 4 uses no property of Algorithm 1.
--
--   **Formalization Note** `delegatingGroups d f K` folds `delegStep` over $i=2,\dots,K$ from the list `[1]`, and `delegAt D j` is the $j$-th entry $r_j$ (1-based). The first conjunct is the statement for all pairs, `List.Pairwise`; the second is the indexed form.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.1, p. 10: construction of N* (steps 1-3) and 'The construction implies the following ordering property. Claim 4. d_{r_i} < d_{r_j} and f_{r_i} < f_{r_j} for all t >= j > i > 0.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem delegating_groups_ordering (d f : ℕ → ℕ) (K : ℕ) :
    let D := ChoresWMMS.delegatingGroups d f K
    D.Pairwise (fun x y => x < y ∧ d x < d y ∧ f x < f y) ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ D.length →
        d (delegAt D i) < d (delegAt D j) ∧ f (delegAt D i) < f (delegAt D j) := by sorry

end ChoresWMMS
