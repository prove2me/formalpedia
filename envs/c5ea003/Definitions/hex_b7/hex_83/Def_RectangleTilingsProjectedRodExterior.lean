-- Prove2me | Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
-- name    : RectangleTilingsProjectedRodExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:54:07.34823+00:00
-- url     : https://prove2.me/theorems/b7833430-11f9-5960-92b9-db1e6c5be5fe
-- title:
--   RectangleTilingsProjectedRodExterior

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting

/-!
# Connected literal exteriors of separated rods with clipped contacts

Each obstacle has two nonspanning coordinates. Its one-cell collar is
clipped at actual ambient contacts, is connected by literal annular paths,
captures every exposed unit neighbour, and avoids all other obstacles.
No bound on the remaining coordinate is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedRodExterior

open TerminalEscapes

def collarOuter (B R : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 3 :=
  ⟨fun j => max (B.lower j) (R.lower j - 1), fun j => min (B.upper j) (R.upper j + 1)⟩

def NonspanningTwo (B R : HalfOpenLatticeBox 3) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧
    (B.lower j < R.lower j ∨ R.upper j < B.upper j) ∧
    (B.lower k < R.lower k ∨ R.upper k < B.upper k)

theorem nested_collar (B R : HalfOpenLatticeBox 3) (h : R.IsNestedIn B) :
    R.IsNestedIn (collarOuter B R) ∧ (collarOuter B R).IsNestedIn B := by
  have hLow (j : Fin 3) : (collarOuter B R).lower j ≤ R.lower j :=
    max_le (h j).1 (by omega)
  have hHigh (j : Fin 3) : R.upper j ≤ (collarOuter B R).upper j :=
    le_min (h j).2.2 (by omega)
  refine ⟨fun j => ⟨hLow j, (h j).2.1, hHigh j⟩, fun j => ?_⟩
  exact ⟨le_max_left _ _, (hLow j).trans ((h j).2.1.trans (hHigh j)), min_le_left _ _⟩

theorem collar_gap (B R : HalfOpenLatticeBox 3) (j : Fin 3)
    (h : B.lower j < R.lower j ∨ R.upper j < B.upper j) :
    ∃ side : Bool, (annularGridInterval (collarOuter B R) R j (some side)).1 <
      (annularGridInterval (collarOuter B R) R j (some side)).2 := by
  rcases h with h | h
  · refine ⟨false, ?_⟩
    change max (B.lower j) (R.lower j - 1) < R.lower j
    exact max_lt h (by omega)
  · refine ⟨true, ?_⟩
    change R.upper j < min (B.upper j) (R.upper j + 1)
    exact lt_min h (by omega)

theorem collar_nonempty (B R : HalfOpenLatticeBox 3) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : NonspanningTwo B R) :
    ((collarOuter B R).cells \ R.cells).Nonempty := by
  obtain ⟨j, _, _, hJ, _⟩ := hGap
  have hN := (nested_collar B R hNest).1
  rcases hJ with hJ | hJ
  · let u := Function.update R.lower j ((collarOuter B R).lower j)
    have hLower : (collarOuter B R).lower j < R.lower j := max_lt hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨le_rfl, hLower.trans ((hPos j).trans_le (hN j).2.2)⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).1
      simp only [u, Function.update_self] at hh
      omega
  · let u := Function.update R.lower j (R.upper j)
    have hUpper : R.upper j < (collarOuter B R).upper j := lt_min hJ (by omega)
    refine ⟨u, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simp only [u, Function.update_self]
        exact ⟨(hN j).1.trans (hPos j).le, hUpper⟩
      · simp only [u, Function.update_of_ne hk]
        exact ⟨(hN k).1, (hPos k).trans_le (hN k).2.2⟩
    · intro hu
      have hh := (hu j).2
      simp only [u, Function.update_self] at hh
      omega

theorem collar_connected (B R : HalfOpenLatticeBox 3) (hNest : R.IsNestedIn B)
    (hPos : ∀ j, R.lower j < R.upper j) (hGap : NonspanningTwo B R) :
    RegionPathConnected WireGridAdjacent ((collarOuter B R).cells \ R.cells) := by
  obtain ⟨j, k, hjk, hJ, hK⟩ := hGap
  obtain ⟨sj, hsJ⟩ := collar_gap B R j hJ
  obtain ⟨sk, hsK⟩ := collar_gap B R k hK
  intro u v hu hv
  have hu' : u ∈ (collarOuter B R).finsetCells \ R.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((collarOuter B R).mem_finsetCells_iff _).mpr hu.1,
      fun h => hu.2 ((R.mem_finsetCells_iff _).mp h)⟩
  have hv' : v ∈ (collarOuter B R).finsetCells \ R.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((collarOuter B R).mem_finsetCells_iff _).mpr hv.1,
      fun h => hv.2 ((R.mem_finsetCells_iff _).mp h)⟩
  have hp := shell_unit_connected (collarOuter B R) R (nested_collar B R hNest).1
    hPos j k hjk sj sk hsJ hsK u v hu' hv'
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  obtain ⟨axis, hs, he⟩ := h.2.2
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨((collarOuter B R).mem_finsetCells_iff _).mp hx.1,
      fun hr => hx.2 ((R.mem_finsetCells_iff _).mpr hr)⟩,
    ⟨((collarOuter B R).mem_finsetCells_iff _).mp hz.1,
      fun hr => hz.2 ((R.mem_finsetCells_iff _).mpr hr)⟩,
    axis, hs.imp Eq.symm Eq.symm, he⟩

/-- Exact exterior connectivity for finitely many separated literal rods
or boxes, including contacts with different ambient faces and corners.
Only two nonspanning coordinates per obstacle are needed. -/
theorem connected_exterior {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3)
    (hNest : ∀ i ∈ I, (R i).IsNestedIn B)
    (hPos : ∀ i ∈ I, ∀ j, (R i).lower j < (R i).upper j)
    (hGap : ∀ i ∈ I, NonspanningTwo B (R i))
    (hSep : (I : Set ι).Pairwise fun i j => (R i).SeparatedBy (R j) 1) :
    RegionPathConnected WireGridAdjacent (cohortCommonExterior B I R : Set (Site 3)) := by
  classical
  let collar (i : ι) := (collarOuter B (R i)).cells \ (R i).cells
  have hSafe (i : ι) (hi : i ∈ I) : collar i ⊆ B.cells \ {u | ∃ j ∈ I, u ∈ (R j).cells} := by
    intro u hu
    have hEN := (nested_collar B (R i) (hNest i hi)).2
    refine ⟨fun axis => ⟨(hEN axis).1.trans (hu.1 axis).1,
      (hu.1 axis).2.trans_le (hEN axis).2.2⟩, ?_⟩
    rintro ⟨j, hj, huj⟩
    by_cases he : i = j
    · exact hu.2 (he ▸ huj)
    obtain ⟨axis, h | h⟩ := hSep hi hj he
    · have huE := hu.1 axis
      have huR := huj axis
      change _ ∧ u axis < min (B.upper axis) ((R i).upper axis + 1) at huE
      have hm := min_le_right (B.upper axis) ((R i).upper axis + 1)
      omega
    · have huE := hu.1 axis
      have huR := huj axis
      change max (B.lower axis) ((R i).lower axis - 1) ≤ u axis ∧ _ at huE
      have hm := le_max_right (B.lower axis) ((R i).lower axis - 1)
      omega
  have hFront (i : ι) (hi : i ∈ I) {u v : Site 3}
      (hu : u ∈ B.cells \ (R i).cells) (_hv : v ∈ B.cells)
      (hvR : v ∈ (R i).cells) (hUV : WireGridAdjacent u v) : u ∈ collar i := by
    refine ⟨?_, hu.2⟩
    obtain ⟨axis, hs, he⟩ := hUV
    intro j
    have huB := hu.1 j
    have hv := hvR j
    have hExpand : (R i).lower j - 1 ≤ u j ∧ u j < (R i).upper j + 1 := by
      by_cases hj : j = axis
      · subst j
        rcases hs with hs | hs <;> omega
      · rw [he j hj]
        omega
    exact ⟨max_le huB.1 hExpand.1, lt_min huB.2 hExpand.2⟩
  have hp := regionPathConnected_remove_nodes_with_collars (fun _ _ h => h.symm) I
    (fun i => (R i).cells) collar B.facePathConnected
    (fun i hi => collar_connected B (R i) (hNest i hi) (hPos i hi) (hGap i hi))
    (fun i hi => collar_nonempty B (R i) (hNest i hi) (hPos i hi) (hGap i hi)) hSafe hFront
  have hEq : (cohortCommonExterior B I R : Set (Site 3)) = B.cells \ {u | ∃ i ∈ I, u ∈ (R i).cells} := by
    ext u
    simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  rwa [hEq]



end ContinuousRectangleTilings.ProjectedRodExterior

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings


