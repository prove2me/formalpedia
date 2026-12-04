-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.TwoAxisCondition.exists_periodicRoom_arrayUpdates_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:10:55.638011+00:00
-- url     : https://prove2.me/submissions/41d0c99f-bb44-4c7e-94c7-99dfc02aa2f7

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_6a.hex_16.Def_RectangleTilingsBoundedHoleSchedule
import Theorems.hex_21.hex_6d.Thm_ContinuousRectangleTilings_ProjectedArray_arrayHeightStage_positive

/-!
# Positive strips from a lower-dimensional tiling

A tiling of a transverse rectangle by the projected palette lifts
through any literal first-coordinate interval divisible by every
selected original first side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings















theorem tailPrismBox_tailLatticeBox {n : ℕ} (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox (n + 1)) :
    tailPrismBox a L (tailLatticeBox B) = B.axisSlab 0 a (a + (L : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [tailPrismBox, tailLatticeBox, HalfOpenLatticeBox.axisSlab, Fin.succ_ne_zero]







end ContinuousRectangleTilings

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-! Original upward array updates in an actual physical stationary slab. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open BoundedHoleSchedule

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



theorem upwardWithPhysicalBackground_positive (A : ArrayBoundary P movie scale) (inc : ArrayCarrier P → ℕ)
    (M height : ℕ) (start : ℤ) (base blocked : Finset (Site 3)) (hBlocked : blocked ⊆ base)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ height)
    (hFit : ∀ p ∈ A.carriers, A.height p + inc p ≤ height)
    (hInc : ∀ p ∈ A.carriers, (p.1.val movie : ℕ) ∣ inc p)
    (hRoom : ∀ p ∈ A.carriers, (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base \ blocked)
    (hFill : FiniteRegionTiling (deleteAxisPalette P movie)
      ((base \ blocked) \ A.carriers.biUnion (fun p => (arrayFootprint movie (A.atom p) scale).finsetCells))) :
    PositiveArrayStage base A (A.upwardBy inc) (extrudedRegion movie start height blocked) start height := by
  let B := A.upwardBy inc
  have hA : A.Fits (base \ blocked) height := fun p hp => ⟨by have h := hFit p hp; omega, hRoom p hp⟩
  have hB : B.Fits (base \ blocked) height := fun p hp => ⟨hFit p hp, hRoom p hp⟩
  have hIn : A.below start ⊆ extrudedRegion movie start height (base \ blocked) := ArrayBoundary.below_subset hA start
  have hOut : B.above start height ⊆ extrudedRegion movie start height (base \ blocked) := ArrayBoundary.above_subset hB start
  have hDis : Disjoint (extrudedRegion movie start height blocked) (extrudedRegion movie start height (base \ blocked)) :=
    extrudedRegion_disjoint movie start height Finset.sdiff_disjoint.symm
  have hBase (p : ArrayCarrier P) (hp : p ∈ A.carriers) :
      (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base := (hRoom p hp).trans Finset.sdiff_subset
  have hTile := arrayHeightStage_positive A.carriers movie M scale height start (base \ blocked) A.atom inc
    hM hH hFit hInc hRoom A.disjoint hFill
  change FiniteRegionTiling P (extrudedRegion movie start height (base \ blocked) \
    (A.below start ∪ B.above start height)) at hTile
  refine ⟨(fun p hp => ⟨(hA p hp).1, hBase p hp⟩), (fun p hp => ⟨hFit p hp, hBase p hp⟩), ?_, ?_,
    hDis.mono_right (Finset.union_subset hIn hOut), ?_⟩
  · intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hBlocked hb⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨_, hUp, hu⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    obtain ⟨hLow, _, hv⟩ := (mem_extrudedRegion _ _ _ _ _).mp hv
    by_cases h : p = q
    · subst q
      change u movie < start + (A.height p : ℤ) at hUp
      change start + ((A.height p + inc p : ℕ) : ℤ) ≤ u movie at hLow
      omega
    · exact Finset.disjoint_left.mp (A.disjoint hp hq h) hu hv
  · rw [extrudedRegion_sdiff_set, sdiff_sdiff_left] at hTile
    exact hTile



end ContinuousRectangleTilings.ProjectedArray

end

/-! Original upward updates in a period-sided array room. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open BoundedHoleSchedule

variable {P : Finset (Box 4)}

/-- The update room is filled with the projected originals around the
actual fixed tracks, and the original tile of every track fills its
individual positive height increment. Taking all increments zero gives
a waiting room over the same physical array footprints. -/
theorem TwoAxisCondition.exists_periodicRoom_arrayUpdates_four_p2mProof_dfe15802fcae
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ maxCount : ℕ, ∃ gap room : ℕ,
        ∀ (B : HalfOpenLatticeBox 3) (A : ArrayBoundary P movie scale)
          (inc : ArrayCarrier P → ℕ) (start : ℤ) (height : ℕ),
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        A.carriers.card ≤ maxCount →
        (∀ p ∈ A.carriers, ∀ j,
          B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
          (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
        ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie (A.atom p) scale).SeparatedBy
            (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
        (M : ℕ) ∣ height →
        (∀ p ∈ A.carriers, A.height p + inc p ≤ height) →
        (∀ p ∈ A.carriers, (p.1.val movie : ℕ) ∣ inc p) →
        PositiveArrayStage B.finsetCells A (A.upwardBy inc) ∅ start height := by
  let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hQ := hP.deleteAxisPalette movie
  obtain ⟨D, hD, fill⟩ := hQ.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hMQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (movie.succAbove j)
  obtain ⟨minimum, hMin, fill⟩ := fill M hMQ hDM
  refine ⟨minimum, hMin, fun scale hScale count => ?_⟩
  obtain ⟨margin, sep, room, fill⟩ := fill count (scale * (M : ℕ))
  let gap := max margin sep
  refine ⟨gap, room, ?_⟩
  intro B A inc start H hB hPeriod hCount hMargin hSep hH hFit hInc
  let depth := (B.upper 0 - B.lower 0).toNat
  let foot (p : ArrayCarrier P) := arrayFootprint movie (A.atom p) scale
  let blocked := A.carriers.biUnion fun p => (foot p).finsetCells
  have hOrder (j : Fin 3) : B.lower j ≤ B.upper j := by
    have h := (Int.natCast_nonneg room).trans (hB j)
    omega
  have hDepth : (depth : ℤ) = B.upper 0 - B.lower 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hOrder 0))
  have hExact : tailPrismBox (B.lower 0) depth (tailLatticeBox B) = B := by
    rw [tailPrismBox_tailLatticeBox]
    have hEnd : B.lower 0 + (depth : ℤ) = B.upper 0 := by omega
    rw [hEnd, HalfOpenLatticeBox.axisSlab_eq_self]
  have hThin (p : ArrayCarrier P) (j : Fin 3) : (minimum : ℤ) ≤ (foot p).upper j - (foot p).lower j := by
    change _ ≤ (arrayFootprint movie (A.atom p) scale).upper j - _
    rw [arrayFootprint_width]
    have h := Nat.mul_le_mul_left scale (deleteAxisBox movie (A.atom p).tile.val j).pos
    exact Int.ofNat_le.mpr (hScale.trans (by simpa only [Nat.mul_one] using h))
  have hWide (p : ArrayCarrier P) (j : Fin 3) : (foot p).upper j - (foot p).lower j ≤ (scale * (M : ℕ) : ℕ) := by
    change (arrayFootprint movie (A.atom p) scale).upper j - _ ≤ _
    rw [arrayFootprint_width]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left scale
      (Nat.le_of_dvd M.pos (hM p.1.val p.1.property (movie.succAbove j))))
  have hNest (p : ArrayCarrier P) (hp : p ∈ A.carriers) : (foot p).IsNestedIn B := by
    intro j
    have h : B.lower j + (gap : ℤ) ≤ (foot p).lower j ∧ (foot p).upper j + (gap : ℤ) ≤ B.upper j :=
      hMargin p hp j
    have ht := (Int.natCast_nonneg minimum).trans (hThin p j)
    have hg := Int.natCast_nonneg gap
    exact ⟨by omega, by omega, by omega⟩
  have hGeometry : Geometry minimum (scale * (M : ℕ)) margin (sep : ℤ)
      (B.lower 0) depth (tailLatticeBox B) A.carriers foot := by
    refine ⟨?_, fun p _ j => hThin p j, fun p _ j => hWide p j, ?_, ?_, ?_⟩
    · rw [hExact]
      exact hNest
    · intro p hp j
      rw [hExact]
      right
      have h : B.lower j + (gap : ℤ) ≤ (foot p).lower j := (hMargin p hp j).1
      have hg : (margin : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_left _ _)
      omega
    · intro p hp j
      rw [hExact]
      right
      have h : (foot p).upper j + (gap : ℤ) ≤ B.upper j := (hMargin p hp j).2
      have hg : (margin : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_left _ _)
      omega
    · intro p hp q hq he
      have hg : (sep : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_right _ _)
      obtain ⟨j, hj⟩ := hSep hp hq he
      change (foot p).upper j + (gap : ℤ) ≤ (foot q).lower j ∨
        (foot q).upper j + (gap : ℤ) ≤ (foot p).lower j at hj
      refine ⟨j, ?_⟩
      exact hj.imp (fun h => by omega) (fun h => by omega)
  have hBlockSub : blocked ⊆ B.finsetCells := Finset.biUnion_subset.mpr (fun p hp => (hNest p hp).finsetCells_subset)
  have hZ : finiteRegionCharge Q (B.finsetCells \ blocked) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hBlockSub,
      hQ.finiteRegionCharge_periodicSide_three M hMQ B hOrder 0 (hPeriod 0)]
    have hBlock : finiteRegionCharge Q blocked = 0 :=
      (FiniteRegionTiling.biUnion A.carriers (fun p => (foot p).finsetCells) A.disjoint
        (fun p _ => arrayFootprint_positive movie (A.atom p) scale)).charge_eq_zero
    rw [hBlock, sub_zero]
  have hHeight : room ≤ depth := Int.ofNat_le.mp (hDepth.symm ▸ hB 0)
  have hFill := fill (tailLatticeBox B) A.carriers foot (B.lower 0) depth
    (fun j => hB j.succ) hHeight hCount hGeometry
  rw [tailPrismCells_box, hExact] at hFill
  have hFree := hFill hZ
  have hEmpty : extrudedRegion movie start H (∅ : Finset (Site 3)) = ∅ := by
    ext u
    simp [mem_extrudedRegion]
  rw [← hEmpty]
  apply upwardWithPhysicalBackground_positive A inc (M : ℕ) H start B.finsetCells ∅ (Finset.empty_subset _)
    (fun R hR => hM R hR movie) hH hFit hInc
  · intro p hp
    simpa using (hNest p hp).finsetCells_subset
  · simpa only [Finset.sdiff_empty] using hFree

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.TwoAxisCondition.exists_periodicRoom_arrayUpdates_four_p2mProof_dfe15802fcae := @ContinuousRectangleTilings.ProjectedArray.TwoAxisCondition.exists_periodicRoom_arrayUpdates_four_p2mProof_dfe15802fcae
