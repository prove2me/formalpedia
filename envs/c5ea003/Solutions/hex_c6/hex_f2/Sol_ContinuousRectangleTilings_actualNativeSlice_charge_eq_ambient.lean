-- Prove2me | solution 1 for ContinuousRectangleTilings.actualNativeSlice_charge_eq_ambient
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:41:42.53264+00:00
-- url     : https://prove2.me/submissions/fc19ad28-3ebb-4045-9bd4-995829514db4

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory

/-!
# Exact projected charge at literal slice heights

The normal exponent remains an integer Laurent exponent. Only the
transverse coefficients are reduced modulo the projected tile ideal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

























section Footprints

variable {ι : Type*}







theorem projectedRegionSlice_extrudedRegion_biUnion (i : Fin 4) (z : ℤ)
    (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ) (base : ι → Finset (Site 3)) :
    projectedRegionSlice i z (ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))) =
      (activeProjectedPorts ports start len z).biUnion base := by
  ext v
  simp only [mem_projectedRegionSlice, Finset.mem_biUnion, activeProjectedPorts, Finset.mem_filter]
  constructor
  · rintro ⟨r, hr, hv⟩
    have h := (mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mp
      ((mem_projectedRegionSlice i z _ v).mpr hv)
    exact ⟨r, ⟨hr, h.1⟩, h.2⟩
  · rintro ⟨r, ⟨hr, hz⟩, hv⟩
    exact ⟨r, hr, (mem_projectedRegionSlice i z _ v).mp
      ((mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mpr ⟨hz, hv⟩)⟩





end Footprints

end ContinuousRectangleTilings

end

/-! Derive the native input charge from the whole original physical residual. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

private theorem mem_insertNth_box {B : HalfOpenLatticeBox 4} (movie : Fin 4) (z : ℤ) (u : Site 3) :
    Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u ∈ B.finsetCells ↔
      (B.lower movie ≤ z ∧ z < B.upper movie) ∧ u ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    refine ⟨by simpa only [Fin.insertNth_apply_same] using h movie, ?_⟩
    intro j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h (movie.succAbove j)
  · rintro ⟨hz, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using hz
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h k

/-- A base-run footprint is neutral on every actual movie slice,
since its original long width is a period multiple in a retained
coordinate. This holds for the raw hole before any reserve is chosen. -/
theorem DirectionalHoleAdmissible.rawBaseRun_projected_charge_zero
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {M g0 B0 G : ℕ}
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) {movie : Fin 4} {A B : HalfOpenLatticeBox 4}
    {kind : DirectionalHoleKind movie} (hB : DirectionalHoleAdmissible A B movie M g0 B0 G kind)
    (hRun : kind.isBaseRun = true) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox B movie).finsetCells = 0 := by
  cases kind with
  | bounded => simp [DirectionalHoleKind.isBaseRun] at hRun
  | movieLong => simp [DirectionalHoleKind.isBaseRun] at hRun
  | baseRun axis hAxis =>
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hAxis
    have hSides (R : Box 3) (hr : R ∈ deleteAxisPalette P movie) (k : Fin 3) : (R k : ℕ) ∣ M := by
      obtain ⟨r, hR, rfl⟩ := Finset.mem_image.mp hr
      exact hM r hR (movie.succAbove k)
    apply (hP.deleteAxisPalette movie).latticeBoxCharge_zero_of_one_multiple_side_three M hSides
      (projectedLatticeBox B movie) (fun k => (hB.nested (movie.succAbove k)).2.1) j
    change (M : ℤ) ∣ B.upper (movie.succAbove j) - B.lower (movie.succAbove j)
    rw [hj]
    exact hB.side_condition.1

/-- Whole-domain neutrality determines the actual band-local native
inventory. Original run footprints disappear only after proving their
projected neutrality, and holes from other bands disappear by the
literal first-slice readback. -/
theorem actualNativeSlice_charge_eq_ambient_p2mProof_75ed65cb53b9
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {ι : Type}
    (M g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (z : ℤ)
    (hz : A.lower movie ≤ z ∧ z < A.upper movie)
    (hBand : band.lower ≤ z ∧ z < band.upper)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M g0 B0 G (kind i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (B i).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun i => (B i).finsetCells)) = 0) :
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let len (i : ι) := ((B i).upper movie - (B i).lower movie).toNat
    let F (i : ι) := (projectedLatticeBox (B i) movie).finsetCells
    finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie z
      (S.biUnion fun i => extrudedRegion movie ((B i).lower movie) (len i) (F i))) =
      finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox A movie).finsetCells := by
  classical
  intro S len F
  let active := I.filter fun i => (B i).lower movie ≤ z ∧ z < (B i).upper movie
  let native := active.filter fun i => (kind i).isBaseRun = false
  let run := active.filter fun i => (kind i).isBaseRun = true
  let Q := deleteAxisPalette P movie
  let base := (projectedLatticeBox A movie).finsetCells
  have hWhole : projectedRegionSlice movie z (I.biUnion fun i => (B i).finsetCells) = active.biUnion F := by
    ext x
    simp only [mem_projectedRegionSlice, Finset.mem_biUnion, active, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨hTime, hX⟩ := (mem_insertNth_box (B := B i) movie z x).mp hx
      exact ⟨i, ⟨hi, hTime⟩, hX⟩
    · rintro ⟨i, ⟨hi, hTime⟩, hx⟩
      exact ⟨i, hi, (mem_insertNth_box (B := B i) movie z x).mpr ⟨hTime, hx⟩⟩
  have hNorm : projectedRegionSlice movie z A.finsetCells = base := by
    ext x
    exact (mem_projectedRegionSlice _ _ _ _).trans
      ((mem_insertNth_box (B := A) movie z x).trans (and_iff_right hz))
  have hInside : active.biUnion F ⊆ base := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    have hN : (projectedLatticeBox (B i) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => (hGeom i (Finset.mem_filter.mp hi).1).nested (movie.succAbove j)
    exact hN.finsetCells_subset hx
  have hAmbient := finiteRegionCharge_projectedSlice_eq_zero P movie z _ hZero
  rw [projectedRegionSlice_sdiff, hNorm, hWhole, finiteRegionCharge_sdiff_of_subset _ _ _ hInside, sub_eq_zero] at hAmbient
  have hNative : activeProjectedPorts S (fun i => (B i).lower movie) len z = native := by
    ext i
    simp only [activeProjectedPorts, active, native, Finset.mem_filter,
      show S = regularPhysicalMovieBandInventory I B movie kind band from rfl, mem_regularPhysicalMovieBandInventory]
    constructor
    · rintro ⟨⟨⟨hi, _⟩, hn⟩, ht⟩
      have hLen : (len i : ℤ) = (B i).upper movie - (B i).lower movie :=
        Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom i hi).nested movie).2.1)
      rw [hLen] at ht
      exact ⟨⟨hi, ht.1, by omega⟩, hn⟩
    · rintro ⟨⟨hi, ht⟩, hn⟩
      have hLen : (len i : ℤ) = (B i).upper movie - (B i).lower movie :=
        Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom i hi).nested movie).2.1)
      exact ⟨⟨⟨hi, z, hBand, ht⟩, hn⟩,
        ⟨ht.1, by rw [hLen]; omega⟩⟩
  rw [projectedRegionSlice_extrudedRegion_biUnion, hNative]
  have hDual : active.biUnion F = native.biUnion F ∪ run.biUnion F := by
    ext x
    simp only [native, run, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨i, hi, hx⟩
      cases he : (kind i).isBaseRun
      · exact Or.inl ⟨i, ⟨hi, he⟩, hx⟩
      · exact Or.inr ⟨i, ⟨hi, he⟩, hx⟩
    · rintro (⟨i, ⟨hi, _⟩, hx⟩ | ⟨i, ⟨hi, _⟩, hx⟩) <;> exact ⟨i, hi, hx⟩
  have hSeparate : (active : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro x hiX hjX
    obtain ⟨hi', ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hT⟩ := Finset.mem_filter.mp hj
    exact Finset.disjoint_left.mp (hPair hi' hj' hne)
      ((mem_insertNth_box (B := B i) movie z x).mpr ⟨ht, hiX⟩)
      ((mem_insertNth_box (B := B j) movie z x).mpr ⟨hT, hjX⟩)
  have hDis : Disjoint (native.biUnion F) (run.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro x hn hr
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hi', he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hf⟩ := Finset.mem_filter.mp hj
    have hne : i ≠ j := fun h => (Bool.false_ne_true (he.symm.trans (h ▸ hf)))
    exact Finset.disjoint_left.mp (hSeparate hi' hj' hne) hxi hxj
  have hRun : finiteRegionCharge Q (run.biUnion F) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ hi _ hj h => hSeparate (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hi', hr⟩ := Finset.mem_filter.mp hi
    exact (hGeom i (Finset.mem_filter.mp hi').1).rawBaseRun_projected_charge_zero hP hM hr
  rw [hDual, finiteRegionCharge_union _ _ _ hDis, hRun, add_zero] at hAmbient
  exact hAmbient.symm



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.actualNativeSlice_charge_eq_ambient_p2mProof_75ed65cb53b9 := @ContinuousRectangleTilings.actualNativeSlice_charge_eq_ambient_p2mProof_75ed65cb53b9
