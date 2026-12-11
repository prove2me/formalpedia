-- Prove2me | Theorems.hex_fd.hex_ea.Thm_MetabelianHyperfinite_cutAbelianPaths
-- name    : MetabelianHyperfinite.cutAbelianPaths
-- status  : Open
-- author  : @username
-- created : 2026-12-11T06:47:58.085494+00:00
-- url     : https://prove2.me/theorems/fdea4730-002b-5594-8862-cc2ad6acd1ea
-- title:
--   Finite path components after removing separated cells
-- statement:
--   On a Borel set $Y$ with fixed projected stabilizer at the chosen quotient stage, fix finite symmetric move sets $J$ in a finitely generated subgroup $D$ of the abelian kernel and $S$ in the ambient stage, both containing the identity. Suppose products of two $S$-labels whose projections lie in the fixed stabilizer can be realized on $Y$ by a common finite set of kernel labels. There are $2^{\mathrm{rk}D}$ $S$-separated Borel cell families inside $Y$ with one common finite set of horizontal labels for within-cell moves. Every component for $J$-paths in the part of $Y$ outside those families has uniformly bounded size.
-- source:
--   Hyperfiniteness of Borel actions of countable metabelian groups, supplied manuscript, December 11, 2026, SHA-256 57874532bb3baebb633302b9c9bb2a66fa75e867bc9d7c5650082c03001b2188, Lemma 4.1

import Definitions.hex_7e.hex_86.Def_MetabelianCells
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- Lemma 4.1. Boundaries in a finitely generated abelian subgroup cut the
remaining move components into uniformly finite sets. The families remain
separated for the prescribed moves in the ambient group. -/
theorem cutAbelianPaths
    (G X : Type*) [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (Qm P : Subgroup (G ⧸ A)) (hQm : Qm.FG) (hP : P ≤ Qm)
    (D : Subgroup G) (hD : D.FG) (hDA : D ≤ A)
    (J S : Finset G)
    (hJ₁ : 1 ∈ J) (hJinv : ∀ g ∈ J, g⁻¹ ∈ J) (hJD : ∀ g ∈ J, g ∈ D)
    (hS₁ : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hSQ : ∀ g ∈ S, QuotientGroup.mk' A g ∈ Qm)
    (Y : Set X) (hY : MeasurableSet Y)
    (hStratum : ∀ x ∈ Y,
      Qm ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) = P)
    (L₀ : Finset G) (hL₀ : ∀ g ∈ L₀, g ∈ A)
    (hRepair : ∀ s ∈ S, ∀ t ∈ S, QuotientGroup.mk' A (s * t) ∈ P →
      ∀ y ∈ Y, moveRel (L₀ : Set G) y ((s * t) • y)) :
    ∃ (F : Fin (2 ^ abelianRank D) → CellFamily G X) (L : Finset G) (N : ℕ),
      (∀ g ∈ L, g ∈ A) ∧
      (∀ i, (F i).support ⊆ Y ∧ (F i).Separated (moveRel (S : Set G)) ∧
        ∀ x y, (F i).rel x y → moveRel (L : Set G) x y) ∧
      let R := Y \ (⋃ i, (F i).support)
      ∀ x ∈ R,
        let C := {y : X | y ∈ R ∧ Relation.ReflTransGen
          (fun z w : X => z ∈ R ∧ w ∈ R ∧ moveRel (J : Set G) z w) x y}
        C.Finite ∧ C.ncard ≤ N := by
  sorry

end MetabelianHyperfinite
