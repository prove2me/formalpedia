-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_regularRoomCorner_neighbor
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:34:11.529488+00:00
-- url     : https://prove2.me/submissions/0b92d714-b31f-45d0-9863-df839ed3b763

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-!
# Annular room shells with removed face arms

The 3-by-3-by-3 partition leaves an edge-and-corner scaffold.
Any retained arm attaches to this scaffold. Every step crosses a full
transverse face of the literal half-open cells.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





















































namespace AnnularRetainedRoom

variable {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex}













theorem cell_width {g : ℤ} (hfat : AnnularRoomMargins outer inner g)
    (u : AnnularRetainedRoom outer inner removed) (i : Fin 3) :
    g ≤ u.cell.upper i - u.cell.lower i := hfat i (u.val i)





end AnnularRetainedRoom







theorem AnnularRetainedRoom.cell_subset_outer
    {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex}
    (c : AnnularRetainedRoom outer inner removed) (hnest : inner.IsNestedIn outer) :
    c.cell.cells ⊆ outer.cells := by
  intro z hz
  have h : z ∈ (annularGridChoices outer inner).biUnion
      (fun r => (annularGridCell outer inner r).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨c.val, (Finset.mem_sdiff.mp c.property).1,
      (c.cell.mem_finsetCells_iff z).mpr hz⟩
  rw [annularGridCells_cover hnest] at h
  exact (outer.mem_finsetCells_iff z).mp (Finset.mem_sdiff.mp h).1







namespace PrivateWireSpec













end PrivateWireSpec





















end ContinuousRectangleTilings

end

/-!
# Exterior detours for finite protected networks

A connected collar containing all exposed neighbours of a removed
piece preserves connectivity. For a straight corridor this collar is
the actual eight-box annulus. Its only uncovered exit sites lie
in the two literal end windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





















namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}









theorem neighbour_mem_collar_or_end (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {x y : Site 3} (hx : x ∉ core.cells) (hy : y ∈ core.cells) (hxy : WireGridAdjacent x y) :
    x ∈ outer.cells \ core.cells ∨ x ∈ endSites outer core axis := by
  obtain ⟨i, hi, ht⟩ := hxy
  by_cases hxo : x ∈ outer.cells
  · exact Or.inl ⟨hxo, hx⟩
  · have hyOuter : y ∈ outer.cells := by
      intro j
      obtain ⟨hlo, _, hhi⟩ := G.nested hg.le j
      exact ⟨hlo.trans (hy j).1, lt_of_lt_of_le (hy j).2 hhi⟩
    have hFail : ¬ (outer.lower i ≤ x i ∧ x i < outer.upper i) := by
      intro hI
      apply hxo
      intro j
      by_cases hj : j = i
      · simpa only [hj] using hI
      · simpa only [ht j hj] using hyOuter j
    have heq : i = axis := by
      by_contra hne
      have hlo := G.transverse i hne (some false)
      have hhi := G.transverse i hne (some true)
      simp only [annularGridInterval] at hlo hhi
      have h := hy i
      rcases hi with hi | hi <;> exact hFail ⟨by omega, by omega⟩
    subst i
    right
    refine ⟨?_, fun j hj => by simpa only [ht j hj] using hy j⟩
    have h := hyOuter axis
    rcases hi with hi | hi <;> omega





end StraightCorridorShell

end ContinuousRectangleTilings

end

/-! Exact connected shell patches of regular rooms with selected open arms. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



/-- On either wall, the actual outer corner is retained for every
collection of occupied central face arms. -/
theorem annularRetainedCorner_mem {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (h : AnnularRoomMargins outer inner g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hRemoved : removed ⊆ annularRoomArms)
    (i : Fin 3) (side : Bool) :
    (fun j => some (if j = i then side else false)) ∈ annularRetainedChoices outer inner removed := by
  let c : AnnularRoomIndex := fun j => some (if j = i then side else false)
  apply Finset.mem_sdiff.mpr
  refine ⟨(mem_annularGridChoices outer inner c).mpr ⟨fun j => ?_, ⟨i, by simp [c]⟩⟩, ?_⟩
  · have hw := h j (c j)
    change (annularGridInterval outer inner j (c j)).1 < (annularGridInterval outer inner j (c j)).2
    omega
  · intro hm
    obtain ⟨k, b, he⟩ := mem_annularRoomArms.mp (hRemoved hm)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ k := exists_ne k
    have hz := congrFun he j
    simp [annularArmIndex, Function.update_of_ne hj] at hz



end ContinuousRectangleTilings

end

/-! A retained regular room corner has a literal free neighbor in the late chart. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

/-- A regular room may touch the ambient wall or a centered tube.
Every nonspanning room still has a retained corner with an actual
adjacent site outside all full nodes and reserved tube cores. -/
theorem exists_regularRoomCorner_neighbor_p2mProof_65f6c82df758 {ι ε : Type}
    (S : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ)
    (p : ι) (hp : p ∈ S) (inner : HalfOpenLatticeBox 3) (fat : ℤ)
    (hf : 0 < fat) (hRoom : AnnularRoomMargins (node p) inner fat)
    (removed : Finset AnnularRoomIndex) (hRemoved : removed ⊆ annularRoomArms)
    (hNest : (node p).IsNestedIn B) (hNonspan : NonspanningTwo B (node p))
    (hPair : (S : Set ι).Pairwise fun i j => (node i).SeparatedBy (node j) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOutside : ∀ e ∈ T, Disjoint (outer e).cells (node p).cells)
    (hCentered : ∀ e ∈ T, ∀ x ∈ (node p).cells,
      x ∈ StraightCorridorShell.endSites (outer e) (core e) (axis e) →
      ∀ j ≠ axis e, inner.lower j ≤ x j ∧ x j < inner.upper j) :
    ∃ c : AnnularRetainedRoom (node p) inner removed, ∃ x ∈ c.cell.cells,
      ∃ y ∈ B.finsetCells \ (S.biUnion (fun u => (node u).finsetCells) ∪
        T.biUnion (fun e => (core e).finsetCells)), WireGridAdjacent y x := by
  obtain ⟨j, _, _, hRoomSide, _⟩ := hNonspan
  have chooseSide : ∃ side : Bool,
      if side then (node p).upper j < B.upper j else B.lower j < (node p).lower j := by
    rcases hRoomSide with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨side, hSide⟩ := chooseSide
  let c : AnnularRetainedRoom (node p) inner removed :=
    ⟨fun i => some (if i = j then side else false), annularRetainedCorner_mem hRoom hf hRemoved j side⟩
  let x := Function.update c.cell.lower j (if side then (node p).upper j - 1 else (node p).lower j)
  let y := Function.update x j (if side then x j + 1 else x j - 1)
  have hx : x ∈ c.cell.cells := by
    intro i
    have h := AnnularRetainedRoom.cell_width hRoom c i
    by_cases hi : i = j
    · subst i
      cases hs : side
      · have hEnd : c.cell.lower j = (node p).lower j := by
          simp [c, AnnularRetainedRoom.cell, annularGridCell, annularGridInterval, hs]
        simp only [x, hs, Bool.false_eq_true, if_false, Function.update_self, hEnd]
        omega
      · have hEnd : c.cell.upper j = (node p).upper j := by
          simp [c, AnnularRetainedRoom.cell, annularGridCell, annularGridInterval, hs]
        simp only [x, hs, if_true, Function.update_self, hEnd]
        omega
    · simp only [x, Function.update_of_ne hi, le_refl, true_and]
      omega
  have hxR : x ∈ (node p).cells :=
    c.cell_subset_outer (hRoom.nested hf.le) hx
  have hAlong (i : Fin 3) (hi : i ≠ j) : y i = x i := Function.update_of_ne hi _ _
  have hStep : WireGridAdjacent y x := by
    refine ⟨j, ?_, hAlong⟩
    cases side <;> simp [y]
  have hyPos : if side then y j = (node p).upper j else y j = (node p).lower j - 1 := by
    cases side <;> simp [x, y]
  have hy : y ∈ B.cells := by
    intro i
    obtain ⟨hl, _, hu⟩ := hNest i
    by_cases hi : i = j
    · subst i
      obtain ⟨hxl, hxu⟩ := hxR j
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hSide hyPos <;> omega
    · rw [hAlong i hi]
      exact ⟨hl.trans (hxR i).1, (hxR i).2.trans_le hu⟩
  have hyRoom (u : ι) (hu : u ∈ S) : y ∉ (node u).cells := by
    intro h
    by_cases he : p = u
    · subst u
      have hh := h j
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hyPos <;> omega
    · obtain ⟨i, hi | hi⟩ := hPair hp hu he
      all_goals
        have hs := hxR i
        have ht := h i
        have hDist : x i - 1 ≤ y i ∧ y i ≤ x i + 1 := by
          by_cases hh : i = j
          · subst i
            cases side <;> simp [y] <;> omega
          · rw [hAlong i hh]
            omega
        omega
  have hyTube (e : ε) (he : e ∈ T) : y ∉ (core e).cells := by
    intro hyC
    have hxO : x ∉ (outer e).cells := fun h => Set.disjoint_left.mp (hOutside e he) h hxR
    have hxC : x ∉ (core e).cells := by
      intro h
      apply hxO
      intro i
      have hn := (hShell e he).nested (hg e he).le i
      exact ⟨hn.1.trans (h i).1, (h i).2.trans_le hn.2.2⟩
    rcases (hShell e he).neighbour_mem_collar_or_end (hg e he) hxC hyC hStep.symm with h | h
    · exact hxO h.1
    · obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ axis e := exists_ne _
      have hr := hCentered e he x hxR h i hi
      have he := hx i
      change (annularGridInterval (node p) inner i (c.val i)).1 ≤ x i ∧
        x i < (annularGridInterval (node p) inner i (c.val i)).2 at he
      by_cases hi' : i = j
      · by_cases hh : side = true
        · simp [c, hi', hh, annularGridInterval] at he
          have hs : x j < inner.upper j := by simpa [hi'] using hr.2
          omega
        · have hs : side = false := by cases side <;> simp_all
          simp [c, hi', hs, annularGridInterval] at he
          have hh' : inner.lower j ≤ x j := by simpa [hi'] using hr.1
          omega
      · simp [c, hi', annularGridInterval] at he
        omega
  refine ⟨c, x, hx, y, Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff y).mpr hy, ?_⟩, hStep⟩
  rintro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨u, hu, hyU⟩ := Finset.mem_biUnion.mp h
    exact hyRoom u hu (((node u).mem_finsetCells_iff y).mp hyU)
  · obtain ⟨e, he, hyE⟩ := Finset.mem_biUnion.mp h
    exact hyTube e he (((core e).mem_finsetCells_iff y).mp hyE)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_regularRoomCorner_neighbor_p2mProof_65f6c82df758 := @ContinuousRectangleTilings.exists_regularRoomCorner_neighbor_p2mProof_65f6c82df758
