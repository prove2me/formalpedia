-- Prove2me | Theorems.hex_e0.hex_5b.Thm_StudentTeacher976_Adaptivity_good_pair_counting_bound
-- name    : StudentTeacher976.Adaptivity.good_pair_counting_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:52:52.627943+00:00
-- url     : https://prove2.me/theorems/e05bc2bc-2398-58fb-899a-a4075ea32cee
-- title:
--   Good-pair incidence counting bound
-- statement:
--   Let $U$ be a finite set and let $k\ge1$. Suppose $G(S,x)$ is a predicate on a subset and an element, with the property that every $k$-element subset $V$ of $U$ contains an element $x$ satisfying $G(V\setminus\{x\},x)$. Then
--
--   $$
--   \binom{|U|}{k}\le
--   \sum_{\substack{S\subseteq U\\|S|=k-1}}
--   \bigl|\{x\in U\setminus S:G(S,x)\}\bigr|.
--   $$
--
--   The sum counts good pairs with a $(k-1)$-element first component. This is the counting step immediately following Claim 3.1 in the source. It supplies the averaging bound used to choose each part of the polynomial advice cover. No assumption $k\le|U|$ is needed: if $k>|U|$, the left side is zero.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p.20, counting paragraph immediately following Claim 3.1.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
set_option autoImplicit false
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.good_pair_counting_bound {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    U.card.choose k ≤ ∑ S ∈ U.powersetCard (k - 1),
      (U.filter fun x => x ∉ S ∧ G S x).card := by sorry
