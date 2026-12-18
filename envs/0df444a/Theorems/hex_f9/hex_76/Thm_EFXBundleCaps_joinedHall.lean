-- Prove2me | Theorems.hex_f9.hex_76.Thm_EFXBundleCaps_joinedHall
-- name    : EFXBundleCaps.joinedHall
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-17T00:26:37.177483+00:00
-- url     : https://prove2.me/theorems/f976f8ee-f1f5-5958-abc7-214ac61e8b40
-- title:
--   Complete EFX across consecutive cap intervals
-- statement:
--   Let $I,J$ be disjoint groups of $k,r\ge1$ agents and $G$ a set of $m$ goods. Valuations are real functions on bundles. Each agent in $I$ is monotone under inclusion. Each $j\in J$ has an exception set $L_j$ and satisfies $v_j(X)\le v_j(Y)$ whenever $|X|\le |Y\setminus L_j|$. For each nonempty $U\subseteq J$, at most $2(r-|U|)$ goods belong to all $L_j$ with $j\in U$. Assume $3\le b\le r+2$, $(b-1)(k-1)\le r+2$ and $3k+2r-1\le m\le k+(b+1)r+b$. Then there is a partition into labeled bundles, allowing empty parts, in which every agent weakly prefers its own bundle to every bundle after deletion of any one good, including a good of zero marginal value.
-- source:
--   Bundle caps and exceptional goods in envy-free allocation up to any good, manuscript, Corollary 3, p. 3

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Hall.Finite

open Finset

theorem EFXBundleCaps.joinedHall {I J G : Type} [Fintype I] [Fintype J] [Fintype (I ⊕ J)] [Fintype G] [DecidableEq G]
    {b : ℕ} [Nonempty I] (v : I ⊕ J → Finset G → ℝ) (L : J → Finset G)
    (hm : ∀ i : I, Monotone (v (.inl i)))
    (hu : ∀ j : J, ∀ S T : Finset G, S.card ≤ (T \ L j).card → v (.inr j) S ≤ v (.inr j) T)
    (hall : ∀ S : Finset J, S.Nonempty →
      2*S.card + (univ.filter fun g => ∀ j ∈ S, g ∈ L j).card ≤ 2*Fintype.card J)
    (hr : 0 < Fintype.card J) (hb : 3 ≤ b)
    (small : b ≤ Fintype.card J + 2)
    (bridge : (b-1)*(Fintype.card I - 1) ≤ Fintype.card J + 2)
    (hl : 3*Fintype.card I + 2*Fintype.card J ≤ Fintype.card G + 1)
    (hc : Fintype.card G ≤ Fintype.card I + (b+1)*Fintype.card J + b) :
    ∃ C : I ⊕ J → Finset G, (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ i j, ∀ g ∈ C j, v i ((C j).erase g) ≤ v i (C i)) ∧
    (univ \ univ.biUnion C) = ∅ := by sorry
