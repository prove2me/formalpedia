-- Prove2me | Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
-- name    : RectangleTilingsRoutedPhysicalFiller
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:50:56.221339+00:00
-- url     : https://prove2.me/theorems/382fa4b1-6d6b-5884-9570-c523b2e7b71b
-- title:
--   RectangleTilingsRoutedPhysicalFiller

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_6a.hex_16.Def_RectangleTilingsBoundedHoleSchedule
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Positive routed complexes with arbitrary bounded physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings
namespace RoutedFragmentHoles.Family

open BoundedHoleSchedule

variable {V E : Type} {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : RoutedFragmentHoles.Family (E := E) P cell M a K gap)

theorem all_physical_geometry {ι : Type} [Fintype E] (minimum bound margin separation : ℕ)
    (hMin : 0 < minimum) (hMinA : minimum ≤ a) (hMargin : margin ≤ gap) (hSeparation : separation ≤ gap)
    (old : Finset ι) (H : ι → HalfOpenLatticeBox 3) (v : V)
    (hOrdered : (cell v).lower 0 ≤ (cell v).upper 0)
    (hNested : ∀ p ∈ old, (H p).IsNestedIn (cell v))
    (hThickness : ∀ p ∈ old, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
      (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hBoundary : ∀ p ∈ old, ∀ j,
      ((H p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell v).lower j) ∧
      ((H p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H p).upper j))
    (hOldSep : (old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (gap : ℤ))
    (hOuter : Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells)
    (hAvoid : ∀ e, (v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) →
      Disjoint (F.outer e).frame.box.finsetCells (old.biUnion (fun p => (H p).finsetCells))) :
    Geometry minimum (max bound (2 * (a * M))) margin (separation : ℤ)
      ((cell v).lower 0) (depth (cell v)) (footprint (cell v)) (F.allIndices old v) (F.allBox H v) := by
  have ha : 0 < a := hMin.trans_le hMinA
  have hBounds : ∀ p ∈ F.allIndices old v, ∀ j,
      (minimum : ℤ) ≤ (F.allBox H v p).upper j - (F.allBox H v p).lower j ∧
      (F.allBox H v p).upper j - (F.allBox H v p).lower j ≤ ((max bound (2 * (a * M)) : ℕ) : ℤ) := by
    intro p hp j
    cases p with
    | inl p =>
      obtain ⟨hl, hu⟩ := hThickness p (by simpa only [allIndices, Finset.inl_mem_disjSum] using hp) j
      exact ⟨hl, hu.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
    | inr p =>
      obtain ⟨hl, hu, _⟩ := F.thickness v p j
      refine ⟨(Int.ofNat_le.mpr hMinA).trans hl, hu.trans ?_⟩
      exact_mod_cast le_max_right bound (2 * (a * M))
  have hB := F.all_boundary_clearance ha old H v hBoundary
  have hS := F.all_separated ha old H v (fun p hp j => by have := (hThickness p hp j).1; omega)
    hOldSep hOuter hAvoid
  apply geometry_of_ambient (cell v) hOrdered minimum (max bound (2 * (a * M))) margin separation
    (F.allIndices old v) (F.allBox H v) (F.all_nested ha old H v hNested)
    (fun p hp j => (hBounds p hp j).1) (fun p hp j => (hBounds p hp j).2)
  · intro p hp j
    exact (hB p hp j).1.imp id (fun hg => by omega)
  · intro p hp j
    exact (hB p hp j).2.imp id (fun hg => by omega)
  · intro p hp q hq hpq
    obtain ⟨j, hj⟩ := hS hp hq hpq
    exact ⟨j, hj.imp (fun hg => by omega) (fun hg => by omega)⟩

end RoutedFragmentHoles.Family

/-- No congruence or macro-width restrictions are placed on the original
holes. Their physical endpoints and the supplied outer face windows are
retained in the resulting positive tiling. -/
theorem TwoAxisCondition.exists_routedFatComplex_physicalHole_fill_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum a : ℕ, 0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
      ∀ (N oldCount oldBound : ℕ) (C : Finset (RectangleChargeRing P)),
      ∃ K gap room : ℕ,
      ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
        (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3),
      Fintype.card V ≤ N →
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
      (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
      (∀ v, (old v).card ≤ oldCount) →
      (∀ v p, p ∈ old v → (H v p).IsNestedIn (cell v)) →
      (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
      (∀ v p, p ∈ old v → ∀ j,
        ((H v p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H v p).lower j - (cell v).lower j) ∧
        ((H v p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H v p).upper j)) →
      (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (gap : ℤ)) →
      ∀ (adj : V → V → Prop) (root : V), Symmetric adj →
      (∀ v, Relation.ReflTransGen adj root v) →
      (∀ v, finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) ∈ C) →
      finiteRegionCharge P (Finset.univ.biUnion (fun v =>
        (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) = 0 →
      ∀ frame : ∀ u v, u < v → adj u v → OrientedFatFaceFrame cell (a * M + gap) u v,
      (∀ u v huv hAdj j, j ≠ (frame u v huv hAdj).frame.axis →
        2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (frame u v huv hAdj).frame.box.upper j - (frame u v huv hAdj).frame.box.lower j) →
      (∀ u v huv hAdj, Disjoint (frame u v huv hAdj).frame.box.finsetCells
        ((old u).biUnion (fun p => (H u p).finsetCells) ∪ (old v).biUnion (fun p => (H v p).finsetCells))) →
      FiniteRegionTiling P (Finset.univ.biUnion (fun v =>
        (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) := by
  classical
  obtain ⟨D, hD, hPhysical⟩ := hP.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hPhysical⟩ := hPhysical M hM hDM
  let a := (minimum + 1) * (M : ℕ) + 1
  have hMinA : minimum ≤ a := by
    have hm := Nat.mul_le_mul_left (minimum + 1) M.pos
    simp only [Nat.mul_one] at hm
    dsimp only [a]
    omega
  have ha : 0 < a := hMin.trans_le hMinA
  have haM : Nat.ModEq (M : ℕ) a 1 := by simp [Nat.ModEq, a, Nat.add_mod]
  refine ⟨minimum, a, hMin, hMinA, haM, fun N oldCount oldBound C => ?_⟩
  obtain ⟨K, hRoute⟩ := hP.exists_routedFatComplex_fill_with_margin M a M.pos ha haM hM N C
  obtain ⟨margin, separation, room₀, hPhysical⟩ :=
    hPhysical (oldCount + N * N * K) (max oldBound (2 * (a * M)))
  let gap := max margin separation
  let room := max room₀ (2 * (a * M + gap))
  refine ⟨K, gap, room, ?_⟩
  intro V ι inst inst₀ cell old H hN hDisjoint hRoom hCount hNested hThickness hBoundary hOldSep
    adj root hSymm hConn hCharge hZero frame hSlot hClear
  let hole (v : V) := (old v).biUnion (fun p => (H v p).finsetCells)
  have hRoom₀ (v : V) (j : Fin 3) : (room₀ : ℤ) ≤ (cell v).upper j - (cell v).lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom v j)
  have hWide (v : V) (j : Fin 3) :
      2 * ((a * M + gap : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j := by
    have hr := (Int.ofNat_le.mpr (le_max_right room₀ (2 * (a * M + gap)))) |>.trans (hRoom v j)
    exact_mod_cast hr
  apply hRoute hN cell hole hDisjoint adj root hSymm hConn hCharge hZero gap frame hWide hSlot hClear
  intro E inst F hE hOuter hAvoid v hz
  have hOrdered : (cell v).lower 0 ≤ (cell v).upper 0 := by
    have hw := hWide v 0
    have hn : (0 : ℤ) ≤ (a * M + gap : ℕ) := Int.natCast_nonneg _
    omega
  rw [F.residual_eq hDisjoint (old v) (H v) v] at hz ⊢
  have hPrism := BoundedHoleSchedule.prismCells_eq (cell v) hOrdered
  rw [← hPrism] at hz ⊢
  apply hPhysical (BoundedHoleSchedule.footprint (cell v)) (F.allIndices (old v) v) (F.allBox (H v) v)
    ((cell v).lower 0) (BoundedHoleSchedule.depth (cell v)) (fun j => hRoom₀ v j.succ)
  · have hd := BoundedHoleSchedule.depth_cast (cell v) hOrdered
    have hr := hRoom₀ v 0
    omega
  · exact (F.all_count_le (old v) v).trans (Nat.add_le_add (hCount v) (Nat.mul_le_mul_right K hE))
  · exact F.all_physical_geometry minimum oldBound margin separation hMin hMinA
      (le_max_left _ _) (le_max_right _ _) (old v) (H v) v hOrdered (hNested v) (hThickness v)
      (hBoundary v) (hOldSep v) hOuter (fun e he => F.avoids_incident_holes hole hAvoid e v he)
  · exact hz

end ContinuousRectangleTilings


