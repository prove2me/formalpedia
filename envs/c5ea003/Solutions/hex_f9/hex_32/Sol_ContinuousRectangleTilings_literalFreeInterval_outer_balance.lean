-- Prove2me | solution 1 for ContinuousRectangleTilings.literalFreeInterval_outer_balance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:38:48.2014+00:00
-- url     : https://prove2.me/submissions/19f4dd1a-2863-4d87-a875-2c55bad5ce9e

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-! Literal stationary physical columns in the periodic intervals between events. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings





private theorem mem_box_of_slice {B : HalfOpenLatticeBox 4} (movie : Fin 4) (v : Site 4) :
    v ∈ B.finsetCells ↔
      (B.lower movie ≤ v movie ∧ v movie < B.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

/-- Read the complete punctured subset in a stationary interval, and
derive its exact projected neutrality from the full physical region. -/
theorem stationaryMovieInterval_exact {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ) (J : Finset ι) (hJ : J ⊆ I)
    (hLen : 0 < length) (hSpan : ambient.lower movie ≤ lo ∧ lo + (length : ℤ) ≤ ambient.upper movie)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := J.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    let whole := ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)
    extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
      projectedRegionSlice movie lo whole = base \ physical ∧
      finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 := by
  intro base physical whole
  have hRegion : extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base := by
    ext v
    simp only [whole, base, physical, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, mem_extrudedRegion,
      mem_box_of_slice movie]
    constructor
    · rintro ⟨hl, hu, hb, hn⟩
      refine ⟨⟨⟨⟨hSpan.1.trans hl, hu.trans_le hSpan.2⟩, hb⟩, ?_⟩, hl, hu, hb⟩
      · rintro ⟨p, hp, hT, hf⟩
        exact hn ⟨p, (hFixed p hp _ hl hu).mp hT, hf⟩
    · rintro ⟨⟨_, hn⟩, hl, hu, hb⟩
      refine ⟨hl, hu, hb, ?_⟩
      rintro ⟨p, hp, hf⟩
      exact hn ⟨p, hJ hp, (hFixed p (hJ hp) _ hl hu).mpr hp, hf⟩
  have hSlice : projectedRegionSlice movie lo whole = base \ physical := by
    ext v
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hUeq : u movie = lo := Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) movie lo v
    have hVeq : Fin.removeNth movie u = v := Fin.removeNth_insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hLength : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (by exact_mod_cast hLen)
    rw [mem_projectedRegionSlice]
    change u ∈ whole ↔ v ∈ base \ physical
    have hBase (hv : u ∈ whole) : u ∈ extrudedRegion movie lo length base := by
      have hu : u ∈ ambient.finsetCells := Finset.mem_sdiff.mp hv |>.1
      rw [mem_extrudedRegion, hUeq, hVeq]
      exact ⟨le_rfl, hLength, hVeq ▸ ((mem_box_of_slice movie u).mp hu).2⟩
    have he : u ∈ extrudedRegion movie lo length (base \ physical) ↔ v ∈ base \ physical := by
      rw [mem_extrudedRegion, hUeq, hVeq]
      simp only [le_refl, hLength, true_and]
    rw [← he, hRegion, Finset.mem_inter]
    exact ⟨fun hu => ⟨hu, hBase hu⟩, And.left⟩
  exact ⟨hRegion, hSlice, hSlice ▸ finiteRegionCharge_projectedSlice_eq_zero P movie lo whole hZero⟩

end ContinuousRectangleTilings

end

/-! Exact outside charge for the actual free collector interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem mem_literalMovie_ambient (ambient : HalfOpenLatticeBox 4) (movie : Fin 4) (u : Site 4) :
    u ∈ ambient.finsetCells ↔
      ambient.lower movie ≤ u movie ∧ u movie < ambient.upper movie ∧
        movie.removeNth u ∈ (projectedLatticeBox ambient movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨(h movie).1, (h movie).2, fun j => h (movie.succAbove j)⟩
  · rintro ⟨hl, hu, ht⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact ⟨hl, hu⟩
    · exact ht k

/-- The free collector contributes zero original charge. Consequently
the two literal outside regions have opposite charges, which is the raw
balance premise required by the actual placed-array word theorem. The
upper outside region includes the arbitrary-height final cap. -/
theorem literalFreeInterval_outer_balance_p2mProof_7f180982234e {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ) (J : Finset ι) (hJ : J ⊆ I)
    (hLength : 0 < length)
    (hSpan : ambient.lower movie ≤ lo ∧ lo + (length : ℤ) ≤ ambient.upper movie)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0)
    (hPeriod : ∀ R ∈ P, (R movie : ℕ) ∣ length) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := I.biUnion (fun p => (B p).finsetCells)
    let leftHeight := (lo - ambient.lower movie).toNat
    let rightHeight := (ambient.upper movie - (lo + (length : ℤ))).toNat
    finiteRegionCharge P (extrudedRegion movie (ambient.lower movie) leftHeight base \ physical) +
      finiteRegionCharge P (extrudedRegion movie (lo + (length : ℤ)) rightHeight base \ physical) = 0 := by
  intro base physical leftHeight rightHeight
  let left := extrudedRegion movie (ambient.lower movie) leftHeight base
  let middle := extrudedRegion movie lo length base
  let right := extrudedRegion movie (lo + (length : ℤ)) rightHeight base
  have hLeft : (leftHeight : ℤ) = lo - ambient.lower movie := Int.toNat_of_nonneg (by omega)
  have hRight : (rightHeight : ℤ) = ambient.upper movie - (lo + (length : ℤ)) := Int.toNat_of_nonneg (by omega)
  have hCover : (left ∪ right) ∪ middle = ambient.finsetCells := by
    ext u
    rw [mem_literalMovie_ambient ambient movie u]
    simp only [left, middle, right, Finset.mem_union, mem_extrudedRegion]
    change (((ambient.lower movie ≤ u movie ∧ u movie < ambient.lower movie + (leftHeight : ℤ) ∧
        movie.removeNth u ∈ base) ∨
      (lo + (length : ℤ) ≤ u movie ∧ u movie < lo + (length : ℤ) + (rightHeight : ℤ) ∧
        movie.removeNth u ∈ base)) ∨
      (lo ≤ u movie ∧ u movie < lo + (length : ℤ) ∧ movie.removeNth u ∈ base)) ↔
      (ambient.lower movie ≤ u movie ∧ u movie < ambient.upper movie ∧ movie.removeNth u ∈ base)
    rw [hLeft, hRight]
    rw [show ambient.lower movie + (lo - ambient.lower movie) = lo by ring,
      show lo + (length : ℤ) + (ambient.upper movie - (lo + (length : ℤ))) = ambient.upper movie by ring]
    have hLH : lo ≤ lo + (length : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
    constructor
    · rintro ((⟨hl, hu, hb⟩ | ⟨hl, hu, hb⟩) | ⟨hl, hu, hb⟩)
      · exact ⟨hl, hu.trans_le (hLH.trans hSpan.2), hb⟩
      · exact ⟨(hSpan.1.trans hLH).trans hl, hu, hb⟩
      · exact ⟨hSpan.1.trans hl, hu.trans_le hSpan.2, hb⟩
    · rintro ⟨hl, hu, hb⟩
      by_cases hLo : u movie < lo
      · exact Or.inl (Or.inl ⟨hl, hLo, hb⟩)
      · by_cases hHi : u movie < lo + (length : ℤ)
        · exact Or.inr ⟨le_of_not_gt hLo, hHi, hb⟩
        · exact Or.inl (Or.inr ⟨le_of_not_gt hHi, hu, hb⟩)
  have hLM : Disjoint left middle := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hm := (mem_extrudedRegion _ _ _ _ _).mp hv
    omega
  have hRM : Disjoint right middle := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hr := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hm := (mem_extrudedRegion _ _ _ _ _).mp hv
    omega
  have hLR : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hr := (mem_extrudedRegion _ _ _ _ _).mp hv
    omega
  have hMiddleIn : middle ⊆ ambient.finsetCells := by
    rw [← hCover]
    exact Finset.subset_union_right
  have hRead : middle \ physical = (ambient.finsetCells \ physical) ∩ middle := by
    ext u
    have hSub : u ∈ middle → u ∈ ambient.finsetCells := fun hu => hMiddleIn hu
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  obtain ⟨hExact, _, hNeutral⟩ := stationaryMovieInterval_exact ambient I B movie lo length J hJ
    hLength hSpan hFixed hZero
  have hMiddleZero : finiteRegionCharge P (middle \ physical) = 0 := by
    rw [hRead, ← hExact]
    exact finiteRegionCharge_extruded_zero_of_projected_zero P movie lo length hPeriod _ hNeutral
  have hRawCover : ((left \ physical) ∪ (right \ physical)) ∪ (middle \ physical) =
      ambient.finsetCells \ physical := by
    rw [← hCover]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hRawDis : Disjoint ((left \ physical) ∪ (right \ physical)) (middle \ physical) :=
    Finset.disjoint_union_left.mpr
      ⟨hLM.mono Finset.sdiff_subset Finset.sdiff_subset, hRM.mono Finset.sdiff_subset Finset.sdiff_subset⟩
  have hc := finiteRegionCharge_union P ((left \ physical) ∪ (right \ physical)) (middle \ physical) hRawDis
  rw [hRawCover, hZero, hMiddleZero, add_zero] at hc
  rw [finiteRegionCharge_union P _ _ (hLR.mono Finset.sdiff_subset Finset.sdiff_subset)] at hc
  exact hc.symm

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.literalFreeInterval_outer_balance_p2mProof_7f180982234e := @ContinuousRectangleTilings.literalFreeInterval_outer_balance_p2mProof_7f180982234e
