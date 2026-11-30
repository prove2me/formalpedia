-- Prove2me | Theorems.hex_f6.hex_6e.Thm_ThreeSumFuture_fixed_joint_type_cache_miss_count
-- name    : ThreeSumFuture.fixed_joint_type_cache_miss_count
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:27:34.460043+00:00
-- url     : https://prove2.me/theorems/f66ee846-7440-58e9-9386-2cf18e14e6fa
-- title:
--   Exact cache-miss count for a prescribed joint digit type
-- statement:
--   Fix a reference pair of words $(q_0,p_0)$ on the same finite set of coordinates. Let $Q$ be the full type class of $q_0$, and let $P$ contain only words of the type of $p_0$. Link $q\in Q$ to $p\in P$ when $(q,p)$ has the joint type of $(q_0,p_0)$. Let $d$ be the number of queries linked to $p_0$. For every set $S$ of stored predecessors,
--   $$\sum_{q\in Q}|\{p\in P\setminus S:(q,p)\text{ has the fixed joint type}\}|=|P\setminus S|d.$$
--
--   In particular the identity holds for any selection of stored values, including a store with no weight threshold. When the reference pair is coordinatewise ordered, it gives the exact number of uncached predecessors in the associated joint-type layer of a convolution.
-- source:
--   Original counting lemma for joint-type reconstruction in 3SUM. Context: Jionghan Wang, A refined deterministic 3SUM bound with a certified weighted-cache optimization limit, PROOF.md §1–3, https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/PROOF.md

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

open scoped BigOperators

theorem ThreeSumFuture.fixed_joint_type_cache_miss_count {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (q₀ : I → A) (p₀ : I → B)
    (queryWords : Finset (I → A)) (predecessorWords store : Finset (I → B))
    (hQuery : ∀ q, q ∈ queryWords ↔ ∀ a : A,
      (Finset.univ.filter fun i => q i = a).card = (Finset.univ.filter fun i => q₀ i = a).card)
    (hPred : ∀ p ∈ predecessorWords, ∀ b : B,
      (Finset.univ.filter fun i => p i = b).card = (Finset.univ.filter fun i => p₀ i = b).card)
    (edge : (I → A) → (I → B) → Prop) [DecidableRel edge]
    (hEdge : ∀ q p, edge q p ↔ ∀ ab : A × B,
      (Finset.univ.filter fun i => (q i, p i) = ab).card =
        (Finset.univ.filter fun i => (q₀ i, p₀ i) = ab).card) :
    (∑ q ∈ queryWords, ((predecessorWords \ store).filter fun p => edge q p).card) =
      (predecessorWords \ store).card * (queryWords.filter fun q => edge q p₀).card := by sorry
