-- Prove2me | solution 1 for ContinuousRectangleTilings.HalfOpenLatticeBox.prismObstacle_complement_connected
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:27:01.450478+00:00
-- url     : https://prove2.me/submissions/db45d5b0-ae92-4d8e-800d-eeb3f1c58cd1

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Detours around a planar track confined to a vertical band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem axisSlab_cells_iff (B : HalfOpenLatticeBox 3) (i : Fin 3)
    (l u : ℤ) (x : Site 3) :
    x ∈ (B.axisSlab i l u).cells ↔
      (l ≤ x i ∧ x i < u) ∧ ∀ j ≠ i, B.lower j ≤ x j ∧ x j < B.upper j := by
  constructor
  · intro h
    exact ⟨by simpa [HalfOpenLatticeBox.axisSlab] using h i,
      fun j hj => by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h j⟩
  · intro h j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using h.1
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h.2 j hj

private theorem point_path_along_axis {V : Set (Site 3)} (x : Site 3) (i : Fin 3) (a b : ℤ)
    (h : ∀ z, min a b ≤ z → z ≤ max a b → Function.update x i z ∈ V) :
    Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ WireGridAdjacent x y)
      (Function.update x i a) (Function.update x i b) := by
  let point : HalfOpenLatticeBox 3 := ⟨x, fun j => x j + 1⟩
  let B := point.axisSlab i (min a b) (max a b + 1)
  have hm {z : ℤ} (h₁ : min a b ≤ z) (h₂ : z ≤ max a b) :
      Function.update x i z ∈ B.cells := by
    apply (axisSlab_cells_iff point i _ _ _).mpr
    refine ⟨by simpa using And.intro h₁ (Int.lt_add_one_iff.mpr h₂), ?_⟩
    intro j hj
    simp [point, Function.update_of_ne hj]
  have hs : B.cells ⊆ V := by
    intro u hu
    obtain ⟨hI, hOther⟩ := (axisSlab_cells_iff point i _ _ _).mp hu
    have hEq : Function.update x i (u i) = u := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · rw [Function.update_of_ne hj]
        have hb := hOther j hj
        change x j ≤ u j ∧ u j < x j + 1 at hb
        omega
    rw [← hEq]
    exact h _ hI.1 (Int.lt_add_one_iff.mp hI.2)
  exact regionPath_mono (B.facePathConnected (hm (min_le_left _ _) (le_max_left _ _))
    (hm (min_le_right _ _) (le_max_right _ _))) hs

/-- The complement of a track with arbitrary horizontal cross section
in a strict interior normal band is connected. A vacant pillar joins
the full lower and upper slices. No planar connectivity is needed. -/
theorem HalfOpenLatticeBox.prismObstacle_complement_connected_p2mProof_4dfed875e639
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (H : Set (Site 3))
    (hInvariant : ∀ x z, Function.update x i z ∈ H ↔ x ∈ H)
    (hLo : B.lower i < lo) (hHi : hi < B.upper i) (hBand : lo ≤ hi)
    (w : Site 3) (hw : w ∈ B.cells) (hVacant : w ∉ H) :
    RegionPathConnected WireGridAdjacent (B.cells \ {x | x ∈ H ∧ lo ≤ x i ∧ x i < hi}) := by
  let V := B.cells \ {x | x ∈ H ∧ lo ≤ x i ∧ x i < hi}
  let top := B.upper i - 1
  let dst := Function.update w i top
  have ht : hi ≤ top := by omega
  have hTop : ∀ {x}, x ∈ B.cells → Function.update x i top ∈ (B.axisSlab i top (B.upper i)).cells := by
    intro x hx
    apply (axisSlab_cells_iff B i _ _ _).mpr
    have htop : top < B.upper i := by dsimp [top]; omega
    exact ⟨by simpa using And.intro (le_refl top) htop,
      fun j hj => by simpa only [Function.update_of_ne hj] using hx j⟩
  have hTopSub : (B.axisSlab i top (B.upper i)).cells ⊆ V := by
    intro x hx
    obtain ⟨hz, hs⟩ := (axisSlab_cells_iff B i _ _ _).mp hx
    refine ⟨fun j => ?_, fun h => not_lt_of_ge (ht.trans hz.1) h.2.2⟩
    by_cases hj : j = i
    · subst j
      exact ⟨by omega, hz.2⟩
    · exact hs j hj
  have hLowSub : (B.axisSlab i (B.lower i) lo).cells ⊆ V := by
    intro x hx
    obtain ⟨hz, hs⟩ := (axisSlab_cells_iff B i _ _ _).mp hx
    refine ⟨fun j => ?_, fun h => (not_le_of_gt hz.2) h.2.1⟩
    by_cases hj : j = i
    · subst j
      exact ⟨hz.1, by omega⟩
    · exact hs j hj
  have hUpdate (x : Site 3) (hx : x ∈ B.cells) (z : ℤ) (hl : B.lower i ≤ z) (hu : z < B.upper i) :
      Function.update x i z ∈ B.cells := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using And.intro hl hu
    · simpa only [Function.update_of_ne hj] using hx j
  have hLift (x : Site 3) (hx : x ∈ B.cells) (hLiftable : x ∉ H ∨ hi ≤ x i) :
      Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ WireGridAdjacent x y) x
        (Function.update x i top) := by
    have hz := hx i
    have hb : x i ≤ top := by dsimp [top]; omega
    have hp := point_path_along_axis (V := V) x i (x i) top (fun z hl hu => by
      rw [min_eq_left hb] at hl
      rw [max_eq_right hb] at hu
      refine ⟨hUpdate x hx z (hz.1.trans hl) (by dsimp [top] at hu; omega), ?_⟩
      intro h
      rcases hLiftable with hn | hk
      · exact hn ((hInvariant x z).mp h.1)
      · have h2 : z < hi := by simpa using h.2.2
        omega)
    simpa only [Function.update_eq_self] using hp
  have hTo (x : Site 3) (hx : x ∈ V) :
      Relation.ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ WireGridAdjacent x y) x dst := by
    by_cases h : x i < lo
    · let y := Function.update w i (x i)
      have hxl : x ∈ (B.axisSlab i (B.lower i) lo).cells :=
        (axisSlab_cells_iff B i _ _ _).mpr ⟨⟨(hx.1 i).1, h⟩, fun j _ => hx.1 j⟩
      have hy : y ∈ (B.axisSlab i (B.lower i) lo).cells := by
        apply (axisSlab_cells_iff B i _ _ _).mpr
        exact ⟨by simpa [y] using And.intro (hx.1 i).1 h,
          fun j hj => by simpa only [y, Function.update_of_ne hj] using hw j⟩
      have hFirst := regionPath_mono ((B.axisSlab i (B.lower i) lo).facePathConnected hxl hy) hLowSub
      have hNext := hLift y (hLowSub hy).1 (Or.inl (fun hy => hVacant ((hInvariant w (x i)).mp hy)))
      simpa only [y, Function.update_idem] using hFirst.trans hNext
    · have hCan : x ∉ H ∨ hi ≤ x i := by
        by_cases hz : hi ≤ x i
        · exact Or.inr hz
        · exact Or.inl (fun hH => hx.2 ⟨hH, by omega, by omega⟩)
      exact (hLift x hx.1 hCan).trans (regionPath_mono
        ((B.axisSlab i top (B.upper i)).facePathConnected (hTop hx.1) (hTop hw)) hTopSub)
  intro x y hx hy
  exact (hTo x hx).trans (Relation.ReflTransGen.symmetric
    (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) (hTo y hy))







end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.HalfOpenLatticeBox.prismObstacle_complement_connected_p2mProof_4dfed875e639 := @ContinuousRectangleTilings.HalfOpenLatticeBox.prismObstacle_complement_connected_p2mProof_4dfed875e639
