-- Prove2me | solution 1 for ContinuousRectangleTilings.lowerWallTurnCollar_spec
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:09:25.114682+00:00
-- url     : https://prove2.me/submissions/10585069-06a3-40c3-aa45-b0caa4da36b1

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
import Definitions.hex_09.hex_eb.Def_RectangleTilingsWallTurnCollar
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval

/-! The actual exposed collar of a wall strip followed by a turn. The
lower-left description is transported to the other wall orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings



private theorem mem_rectangle (xlo xhi ylo yhi : ℤ) (u : Site 2) :
    u ∈ (rectangle xlo xhi ylo yhi).cells ↔
      xlo ≤ u 0 ∧ u 0 < xhi ∧ ylo ≤ u 1 ∧ u 1 < yhi := by
  constructor
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
  · intro h j
    fin_cases j
    · exact ⟨h.1, h.2.1⟩
    · exact h.2.2

private theorem connected_union {d : ℕ} {U V : Set (Site d)}
    (hU : RegionPathConnected LatticeUnitAdjacent U) (hV : RegionPathConnected LatticeUnitAdjacent V)
    (x : Site d) (hxU : x ∈ U) (hxV : x ∈ V) :
    RegionPathConnected LatticeUnitAdjacent (U ∪ V) := by
  intro y z hy hz
  have left {a b : Site d} (ha : a ∈ U) (hb : b ∈ U) :=
    regionPath_mono (hU ha hb) (show U ⊆ U ∪ V from Set.subset_union_left)
  have right {a b : Site d} (ha : a ∈ V) (hb : b ∈ V) :=
    regionPath_mono (hV ha hb) (show V ⊆ U ∪ V from Set.subset_union_right)
  have hYX := hy.elim (fun h => left h hxU) (fun h => right h hxV)
  have hXZ := hz.elim (fun h => left hxU h) (fun h => right hxV h)
  exact hYX.trans hXZ







theorem lowerWallTurnCollar_spec_p2mProof_c9905c1546bb (A : HalfOpenLatticeBox 2) (xStart xEnd wallTop yEnd : ℤ)
    (hx : A.lower 0 < xStart) (hxx : xStart < xEnd) (hX : xEnd < A.upper 0)
    (hy : A.lower 1 < wallTop) (hyy : wallTop < yEnd) (hY : yEnd < A.upper 1) :
    let W := lowerWallTurnWall A xEnd wallTop
    let T := lowerWallTurnStem xStart xEnd wallTop yEnd
    let L := W.cells ∪ T.cells
    let collar := lowerWallTurnCollar A xStart xEnd wallTop yEnd
    RegionPathConnected LatticeUnitAdjacent collar ∧ collar.Nonempty ∧ collar ⊆ A.cells \ L ∧
      collar ⊆ (clippedBoxCollarOuter A W).cells ∪ (clippedBoxCollarOuter A T).cells ∧
      ∀ {u v}, u ∈ A.cells \ L → v ∈ L → LatticeUnitAdjacent u v → u ∈ collar := by
  intro W T L collar
  let E := rectangle xEnd (xEnd + 1) (A.lower 1) (yEnd + 1)
  let N := rectangle (xStart - 1) (xEnd + 1) yEnd (yEnd + 1)
  let R := rectangle (xStart - 1) xStart wallTop (yEnd + 1)
  let S := rectangle (A.lower 0) xStart wallTop (wallTop + 1)
  let q : Site 2 := ![xEnd, yEnd]
  let r : Site 2 := ![xStart - 1, yEnd]
  let s : Site 2 := ![xStart - 1, wallTop]
  have hqE : q ∈ E.cells := by apply (mem_rectangle _ _ _ _ _).mpr; simp [q] <;> omega
  have hqN : q ∈ N.cells := by apply (mem_rectangle _ _ _ _ _).mpr; simp [q] <;> omega
  have hrN : r ∈ N.cells := by apply (mem_rectangle _ _ _ _ _).mpr; simp [r] <;> omega
  have hrR : r ∈ R.cells := by apply (mem_rectangle _ _ _ _ _).mpr; simp [r] <;> omega
  have hsR : s ∈ R.cells := by apply (mem_rectangle _ _ _ _ _).mpr; simp [s] <;> omega
  have hsS : s ∈ S.cells := by apply (mem_rectangle _ _ _ _ _).mpr; simp [s] <;> omega
  have hE : RegionPathConnected LatticeUnitAdjacent E.cells := by intro u v hu hv; exact E.unit_connected hu hv
  have hN : RegionPathConnected LatticeUnitAdjacent N.cells := by intro u v hu hv; exact N.unit_connected hu hv
  have hR : RegionPathConnected LatticeUnitAdjacent R.cells := by intro u v hu hv; exact R.unit_connected hu hv
  have hS : RegionPathConnected LatticeUnitAdjacent S.cells := by intro u v hu hv; exact S.unit_connected hu hv
  have hEN := connected_union hE hN q hqE hqN
  have hENR := connected_union hEN hR r (Or.inr hrN) hrR
  refine ⟨connected_union hENR hS s (Or.inr hsR) hsS,
    ⟨q, Or.inl (Or.inl (Or.inl hqE))⟩, ?_, ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ ((E.cells ∪ N.cells) ∪ R.cells) ∪ S.cells := hu
    have bounds : A.lower 0 ≤ u 0 ∧ u 0 < A.upper 0 ∧ A.lower 1 ≤ u 1 ∧ u 1 < A.upper 1 := by
      simp only [Set.mem_union, E, N, R, S, mem_rectangle] at hu'
      omega
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j
      · exact ⟨bounds.1, bounds.2.1⟩
      · exact bounds.2.2
    · simp only [L, W, T, lowerWallTurnWall, lowerWallTurnStem, Set.mem_union, mem_rectangle]
      simp only [Set.mem_union, E, N, R, S, mem_rectangle] at hu'
      omega
  · intro u hu
    have hu' : u ∈ ((E.cells ∪ N.cells) ∪ R.cells) ∪ S.cells := hu
    have hb := hu'
    simp only [Set.mem_union, E, N, R, S, mem_rectangle] at hb
    have entry (Q : HalfOpenLatticeBox 2) (hl : ∀ j, Q.lower j - 1 ≤ u j ∧ u j < Q.upper j + 1)
        (hb : u ∈ A.cells) : u ∈ (clippedBoxCollarOuter A Q).cells :=
      fun j => ⟨max_le (hb j).1 (hl j).1, lt_min (hb j).2 (hl j).2⟩
    have ha : u ∈ A.cells := by
      intro j
      fin_cases j
      · change A.lower 0 ≤ u 0 ∧ u 0 < A.upper 0
        omega
      · change A.lower 1 ≤ u 1 ∧ u 1 < A.upper 1
        omega
    rcases hb with ((h | h) | h) | h
    · by_cases hg : u 1 ≤ wallTop
      · left
        apply entry W _ ha
        intro j
        fin_cases j <;> simp [W, lowerWallTurnWall, rectangle] <;> omega
      · right
        apply entry T _ ha
        intro j
        fin_cases j <;> simp [T, lowerWallTurnStem, rectangle] <;> omega
    · right
      apply entry T _ ha
      intro j
      fin_cases j <;> simp [T, lowerWallTurnStem, rectangle] <;> omega
    · right
      apply entry T _ ha
      intro j
      fin_cases j <;> simp [T, lowerWallTurnStem, rectangle] <;> omega
    · left
      apply entry W _ ha
      intro j
      fin_cases j <;> simp [W, lowerWallTurnWall, rectangle] <;> omega
  · intro u v hu hv h
    change u ∈ ((E.cells ∪ N.cells) ∪ R.cells) ∪ S.cells
    have hA0 := hu.1 0
    have hA1 := hu.1 1
    have hn := hu.2
    change v ∈ W.cells ∪ T.cells at hv
    change u ∉ W.cells ∪ T.cells at hn
    simp only [Set.mem_union, W, T, lowerWallTurnWall, lowerWallTurnStem, mem_rectangle] at hv hn
    simp only [Set.mem_union, E, N, R, S, mem_rectangle]
    obtain ⟨j, hs, he⟩ := h
    fin_cases j
    · have hEq := he 1 (by decide)
      change v 0 = u 0 + 1 ∨ u 0 = v 0 + 1 at hs
      omega
    · have hEq := he 0 (by decide)
      change v 1 = u 1 + 1 ∨ u 1 = v 1 + 1 at hs
      omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.lowerWallTurnCollar_spec_p2mProof_c9905c1546bb := @ContinuousRectangleTilings.lowerWallTurnCollar_spec_p2mProof_c9905c1546bb
