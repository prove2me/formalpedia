-- Prove2me | Definitions.hex_b8.hex_cc.Def_RectangleTilingsClippedAnnularComplex
-- name    : RectangleTilingsClippedAnnularComplex
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:23.97548+00:00
-- url     : https://prove2.me/theorems/b8cc0f5f-0fff-54db-a2df-ebd16543eeae
-- title:
--   RectangleTilingsClippedAnnularComplex

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A fat cell chart for one literal large hole with clipped contacts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem annularPath_attach {outer inner : HalfOpenLatticeBox 3}
    {x y : Fin 3 → Option Bool}
    (h : Relation.ReflTransGen (AnnularGridAdjacent outer inner) x y) :
    ∀ (hx : x ∈ annularGridChoices outer inner) (hy : y ∈ annularGridChoices outer inner),
      Relation.ReflTransGen (fun a b : ↥(annularGridChoices outer inner) =>
        AnnularGridAdjacent outer inner a.val b.val) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => intro _ _; exact .refl
  | tail _ hxy ih =>
    intro hx hy
    have hz := (mem_annularGridChoices _ _ _).mpr hxy.1
    exact (ih hx hz).tail hxy

/-- The shell of an arbitrary literal large rectangular hole is an
exact bounded fat complex when two coordinate directions have a positive
gap. Its adjacency, box sides, and face widths are all literal. -/
theorem exists_clippedAnnularComplex (outer inner : HalfOpenLatticeBox 3)
    (hnest : inner.IsNestedIn outer) (T : ℕ)
    (hFat : ∀ j c, let w := annularGridInterval outer inner j c
      w.1 < w.2 → (T : ℤ) ≤ w.2 - w.1)
    (hInner : ∀ j, inner.lower j < inner.upper j)
    (ax bx : Fin 3) (hne : ax ≠ bx) (sideA sideB : Bool)
    (hA : (annularGridInterval outer inner ax (some sideA)).1 <
      (annularGridInterval outer inner ax (some sideA)).2)
    (hB : (annularGridInterval outer inner bx (some sideB)).1 <
      (annularGridInterval outer inner bx (some sideB)).2) :
    ∃ (n : ℕ) (cell : Fin n → HalfOpenLatticeBox 3) (adj : Fin n → Fin n → Prop) (root : Fin n),
      n ≤ 3 ^ 3 ∧
      Finset.univ.biUnion (fun v => (cell v).finsetCells) = outer.finsetCells \ inner.finsetCells ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (T : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      Symmetric adj ∧ (∀ v, Relation.ReflTransGen adj root v) ∧
      (∀ u v, adj u v → FatRectangularFaceAdjacent (T : ℤ) (cell u) (cell v)) ∧
      ∀ D : ℕ, D ≤ T → ∀ u v, adj u v →
        ∃ F : OrientedFatFaceFrame cell D u v, ∀ j ≠ F.frame.axis,
          (T : ℤ) - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
  classical
  let charts := annularGridChoices outer inner
  let e : Fin charts.card ≃ ↥charts := charts.equivFin.symm
  let cell (v : Fin charts.card) := annularGridCell outer inner (e v).val
  let adj (u v : Fin charts.card) := AnnularGridAdjacent outer inner (e u).val (e v).val
  let ref : Fin 3 → Option Bool := Function.update (fun _ => none) ax (some sideA)
  have hRef : ref ∈ charts := by
    apply (mem_annularGridChoices _ _ _).mpr
    refine ⟨fun j => ?_, ⟨ax, by simp [ref]⟩⟩
    by_cases hj : j = ax
    · subst j
      simpa [annularGridCell, ref] using hA
    · simpa [annularGridCell, annularGridInterval, ref, Function.update_of_ne hj] using hInner j
  let root : Fin charts.card := e.symm ⟨ref, hRef⟩
  have hv (v : Fin charts.card) : AnnularGridValid outer inner (e v).val :=
    (mem_annularGridChoices _ _ _).mp (e v).property
  have hw (v : Fin charts.card) (j : Fin 3) :
      (T : ℤ) ≤ (cell v).upper j - (cell v).lower j := hFat j ((e v).val j) ((hv v).1 j)
  have hAdj (u v : Fin charts.card) (h : adj u v) :
      FatRectangularFaceAdjacent (T : ℤ) (cell u) (cell v) := by
    obtain ⟨axis, hn, he⟩ := annularGridAdjacent_share_face h
    refine ⟨axis, hn, fun j hj => ?_⟩
    have hl : (cell u).lower j = (cell v).lower j := (he j hj).1
    have hu : (cell u).upper j = (cell v).upper j := (he j hj).2
    rw [← hl, ← hu, min_self, max_self]
    exact hw u j
  refine ⟨charts.card, cell, adj, root, annularGridChoices_card_le outer inner, ?_, ?_, hw,
    (fun _ _ h => annularGridAdjacent_symm outer inner h), ?_, hAdj, ?_⟩
  · rw [← annularGridCells_cover hnest]
    ext x
    constructor
    · intro hx
      obtain ⟨v, _, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨(e v).val, (e v).property, hx⟩
    · intro hx
      obtain ⟨v, hv, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨u, hu⟩ := e.surjective ⟨v, hv⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩
      simpa only [cell, hu] using hx
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hne' : (e u).val ≠ (e v).val := fun he => huv (e.injective (Subtype.ext he))
    have hh := annularGridCells_pairwiseDisjoint hnest (e u).property (e v).property hne'
    exact Finset.disjoint_left.mp hh ((cell u).mem_finsetCells_iff x |>.mpr hx)
      ((cell v).mem_finsetCells_iff x |>.mpr hy)
  · intro v
    have hp := annularGrid_connected hInner ax bx hne sideA sideB hA hB
      (e root).val (e v).val (hv root) (hv v)
    have hl := annularPath_attach hp (e root).property (e v).property
    have hmap : Relation.ReflTransGen adj (e.symm (e root)) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun _ _ h => by simpa only [adj, Equiv.apply_symm_apply] using h) hl
    simpa only [Equiv.symm_apply_apply] using hmap
  · intro D hD u v huv
    have hCast : (D : ℤ) ≤ T := by exact_mod_cast hD
    exact exists_orientedFatFaceFrame_of_contact cell D T (hAdj u v huv)
      (fun j => ⟨hCast.trans (hw u j), hCast.trans (hw v j)⟩)

end ContinuousRectangleTilings


