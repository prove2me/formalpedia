-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_scheduledDirectionalMovie_with_recodingGaps_and_padding_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:05:44.754195+00:00
-- url     : https://prove2.me/submissions/12e4a8e6-c067-4e9e-9bac-b76e67af39d0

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
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_e2.hex_51.Def_RectangleTilingsLiteralMovieParameters
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Theorems.hex_97.hex_66.Thm_ContinuousRectangleTilings_exists_directionalMovieSchedule_with_clearance
import Theorems.hex_ef.hex_d7.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_lower_directionalRunWrapper_four
import Theorems.hex_df.hex_fb.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_upper_directionalRunWrapper_four
import Theorems.hex_67.hex_de.Thm_ContinuousRectangleTilings_directionalRunWindow_geometry
import Theorems.hex_a7.hex_66.Thm_ContinuousRectangleTilings_exists_literalMovieChronology_of_nonoverlapping_bands
import Theorems.hex_f7.hex_9b.Thm_ContinuousRectangleTilings_exists_freePeriodicMovieInterval_with_rightSlack

/-! Literal stationary physical columns in the periodic intervals between events. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- A positive movie interval avoiding every assigned event band has
no active base run. All remaining physical footprints are stationary. -/
theorem active_iff_of_clearMovieInterval {ι : Type*} {κ : Type*}
    (I : Finset ι) (isRun : ι → Bool) (A : ι → EventInterval)
    (clusters : Finset κ) (band : κ → EventInterval)
    (outerStart outerFinish start finish lo hi : ℤ) (padding : ℕ)
    (hInside : outerStart ≤ start ∧ start ≤ lo ∧ lo < hi ∧ hi ≤ finish ∧ finish ≤ outerFinish)
    (hClear : ∀ C ∈ clusters, (band C).upper ≤ lo ∨ hi ≤ (band C).lower)
    (hRuns : ∀ p ∈ I, isRun p = true → ∃ C ∈ clusters,
      (if (A p).lower = outerStart then (band C).lower = start else (band C).lower + (padding : ℤ) ≤ (A p).lower) ∧
      (if (A p).upper = outerFinish then (band C).upper = finish else (A p).upper + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, isRun p = false →
      ((A p).lower ≠ outerStart → ∃ C ∈ clusters, (band C).lower ≤ (A p).lower ∧ (A p).lower ≤ (band C).upper) ∧
      ((A p).upper ≠ outerFinish → ∃ C ∈ clusters, (band C).lower ≤ (A p).upper ∧ (A p).upper ≤ (band C).upper))
    (p : ι) (hp : p ∈ I) (z : ℤ) (hz : lo ≤ z ∧ z < hi) :
    ((A p).lower ≤ z ∧ z < (A p).upper) ↔
      isRun p = false ∧ (A p).lower ≤ lo ∧ lo < (A p).upper := by
  have hPad : (0 : ℤ) ≤ padding := Int.natCast_nonneg _
  cases hR : isRun p
  · have hEndpoints := hEnds p hp hR
    have hLo : (A p).lower ≤ lo ∨ hi ≤ (A p).lower := by
      by_cases h : (A p).lower = outerStart
      · exact Or.inl (h.trans_le (hInside.1.trans hInside.2.1))
      · obtain ⟨C, hC, hLower, hUpper⟩ := hEndpoints.1 h
        exact (hClear C hC).imp (hUpper.trans ·) (·.trans hLower)
    have hHi : (A p).upper ≤ lo ∨ hi ≤ (A p).upper := by
      by_cases h : (A p).upper = outerFinish
      · exact Or.inr (hInside.2.2.2.1.trans (hInside.2.2.2.2.trans_eq h.symm))
      · obtain ⟨C, hC, hLower, hUpper⟩ := hEndpoints.2 h
        exact (hClear C hC).imp (hUpper.trans ·) (·.trans hLower)
    simp only [and_self_left, true_and]
    omega
  · obtain ⟨C, hC, hLo, hHi⟩ := hRuns p hp hR
    have hRemain : (A p).upper ≤ lo ∨ hi ≤ (A p).lower := by
      rcases hClear C hC with h | h
      · split_ifs at hHi with he
        · right
          have h₁ := hInside.2.2.1
          have h₂ := hInside.2.2.2.1
          omega
        · left
          omega
      · split_ifs at hLo with he
        · left
          have h₁ := hInside.2.1
          have h₂ := hInside.2.2.1
          omega
        · right
          omega
    have hNo : ¬ ((A p).lower ≤ z ∧ z < (A p).upper) := by omega
    simp [hNo]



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

/-! Exact movie windows for long runs and the cap that they touch. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings







end ContinuousRectangleTilings

namespace ContinuousRectangleTilings

/-- A scheduled run is filled in its literal window, including the
original cap cells if it reaches either exterior face. The same
quantitative bounds work for both inward and forward emission. -/
theorem TwoAxisCondition.exists_scheduled_directionalRunWrapper_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (ambient hole : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible ambient hole movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < ambient.upper j - ambient.lower j) →
      ∀ (bottom top : ℕ) (band : EventInterval),
      ambient.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ ambient.upper movie - (top : ℤ) →
      (if hole.lower movie = ambient.lower movie then band.lower = ambient.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ hole.lower movie) →
      (if hole.upper movie = ambient.upper movie then band.upper = ambient.upper movie - (top : ℤ)
        else hole.upper movie + (padding : ℤ) ≤ band.upper) →
      ∃ (wrapper : HalfOpenLatticeBox 4) (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let start := directionalRunWindowLower ambient hole movie band
        let finish := directionalRunWindowUpper ambient hole movie band
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        wrapper.IsNestedIn ambient ∧ hole.IsNestedIn wrapper ∧
        wrapper.lower movie = start ∧ wrapper.upper movie = finish ∧
        wrapper.lower normal = hole.lower normal ∧ wrapper.upper normal = hole.upper normal ∧
        (∀ j ≠ movie, (M : ℤ) ∣ wrapper.upper j - wrapper.lower j) ∧
        (∀ j ≠ movie, j ≠ normal → wrapper.upper j - wrapper.lower j ≤
          ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
        r ≤ K ∧
        (∀ p, (ports p).lower normal = hole.lower normal ∧ (ports p).upper normal = hole.upper normal ∧
          (if hole.upper movie = ambient.upper movie then (ports p).lower movie = start
            else (ports p).upper movie = finish) ∧ ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole.finsetCells reserved ∧ hole.finsetCells ∪ reserved ⊆ wrapper.finsetCells ∧
        FiniteRegionTiling P (wrapper.finsetCells \ (hole.finsetCells ∪ reserved)) := by
  obtain ⟨D₁, hD₁, up⟩ := hP.exists_upper_directionalRunWrapper_four movie normal hne
  obtain ⟨D₂, _, down⟩ := hP.exists_lower_directionalRunWrapper_four movie normal hne
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hLarge => ?_⟩
  obtain ⟨g₁, pad₁, a₁, K₁, hg₁, ha₁, up⟩ := up M hM ((le_max_left _ _).trans hLarge)
  obtain ⟨g₂, pad₂, a₂, K₂, hg₂, ha₂, down⟩ := down M hM ((le_max_right _ _).trans hLarge)
  let minimum := max g₁ g₂
  let padding := max pad₁ pad₂
  let a := min a₁ a₂
  let K := max K₁ K₂
  have h₁ : g₁ ≤ minimum := le_max_left _ _
  have h₂ : g₂ ≤ minimum := le_max_right _ _
  have hp₁ : pad₁ ≤ padding := le_max_left _ _
  have hp₂ : pad₂ ≤ padding := le_max_right _ _
  have hA₁ : (a : ℤ) ≤ (a₁ : ℤ) := Int.ofNat_le.mpr (min_le_left _ _)
  have hA₂ : (a : ℤ) ≤ (a₂ : ℤ) := Int.ofNat_le.mpr (min_le_right _ _)
  refine ⟨minimum, padding, a, K, hg₁.trans_le h₁, lt_min (hg₁.trans_le ha₁) (hg₂.trans_le ha₂), ?_⟩
  intro basePadding margin bound clearance hPad hClear ambient hole hGeom hWide bottom top band hStart hEnd hLo hHi
  let start := directionalRunWindowLower ambient hole movie band
  let finish := directionalRunWindowUpper ambient hole movie band
  obtain ⟨hL, _, _, hU, _, _, _, hWindow⟩ := directionalRunWindow_geometry ambient hole movie normal hne M minimum
    bound clearance bottom top padding band hGeom (hWide movie hne.symm) ⟨hStart, hEnd⟩ hLo hHi
  have hOrd (j : Fin 4) (hj : j ≠ normal) (_ : j ≠ movie) := hWide j hj
  by_cases hTouch : hole.upper movie = ambient.upper movie
  · rw [if_pos hTouch] at hWindow
    have hS : start + (pad₂ : ℤ) ≤ hole.lower movie :=
      (add_le_add_right (Int.ofNat_le.mpr hp₂) start).trans hWindow.1
    obtain ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR, hPort, hPair, hD, hIn, hTile⟩ :=
      down basePadding margin bound clearance (hp₂.trans hPad) hClear ambient hole
        (hGeom.weaken h₂ le_rfl le_rfl) hOrd start finish hL hS (Or.inl hWindow.2) hU
    refine ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR.trans (le_max_right _ _),
      ?_, hPair, hD, hIn, hTile⟩
    intro p
    obtain ⟨hl, hu, ht, hw⟩ := hPort p
    exact ⟨hl, hu, if_pos hTouch ▸ ht, fun j hj => hA₂.trans (hw j hj)⟩
  · rw [if_neg hTouch] at hWindow
    have hp : (pad₁ : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr hp₁
    have hS : start = hole.lower movie ∨ start + (pad₁ : ℤ) ≤ hole.lower movie :=
      hWindow.1.imp id (fun h => (add_le_add_right hp start).trans h)
    have hE : hole.upper movie + (pad₁ : ℤ) ≤ finish := (add_le_add_right hp (hole.upper movie)).trans hWindow.2
    obtain ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR, hPort, hPair, hD, hIn, hTile⟩ :=
      up basePadding margin bound clearance (hp₁.trans hPad) hClear ambient hole
        (hGeom.weaken h₁ le_rfl le_rfl) hOrd start finish hL hS hE hU
    refine ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR.trans (le_max_left _ _),
      ?_, hPair, hD, hIn, hTile⟩
    intro p
    obtain ⟨hl, hu, ht, hw⟩ := hPort p
    exact ⟨hl, hu, if_neg hTouch ▸ ht, fun j hj => hA₁.trans (hw j hj)⟩

end ContinuousRectangleTilings

end

/-! Literal reservation geometry for the complete family of scheduled runs. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings









theorem directionalRunWindow_in_runBand (A B : HalfOpenLatticeBox 4) (movie : Fin 4)
    (bottom top padding : ℕ) (band : EventInterval)
    (hL : A.lower movie + (bottom : ℤ) ≤ band.lower)
    (hU : band.upper ≤ A.upper movie - (top : ℤ))
    (hLow : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hUp : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    runBandLower A movie bottom band ≤ directionalRunWindowLower A B movie band ∧
      directionalRunWindowUpper A B movie band ≤ runBandUpper A movie top band := by
  constructor
  · by_cases h : B.lower movie = A.lower movie
    · rw [if_pos h] at hLow
      simp [runBandLower, directionalRunWindowLower, hLow, h]
    · rw [directionalRunWindowLower, if_neg h, runBandLower]
      split <;> omega
  · by_cases h : B.upper movie = A.upper movie
    · rw [if_pos h] at hUp
      simp [runBandUpper, directionalRunWindowUpper, hUp, h]
    · rw [directionalRunWindowUpper, if_neg h, runBandUpper]
      split <;> omega







/-- A wrapper has no cells in any other physical hole. When the
other hole meets the window, its separating axis stays transverse. -/
theorem ScheduledRunReserve.avoids_otherHole {A B C W : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {bottom top expansion clearance : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (hB : B.lower movie < B.upper movie)
    (hShort : band.width + bottom + top ≤ clearance) (hGap : 1 + expansion ≤ clearance)
    (hSep : B.SeparatedBy C (clearance : ℤ)) :
    Disjoint W.finsetCells C.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' := (W.mem_finsetCells_iff x).mp hx
  have hy' := (C.mem_finsetCells_iff x).mp hy
  let lo := runBandLower A movie bottom band
  let hi := runBandUpper A movie top band
  have hwidth : hi - lo ≤ (clearance : ℤ) :=
    (runBand_width A movie bottom top band).trans (Int.ofNat_le.mpr hShort)
  have hBIn : lo ≤ B.lower movie ∧ B.lower movie < hi ∧
      B.lower movie ≤ B.lower movie ∧ B.lower movie < B.upper movie := by
    exact ⟨R.in_band.1.trans (R.contains_hole movie).1,
      hB.trans_le ((R.contains_hole movie).2.2.trans R.in_band.2), le_rfl, hB⟩
  obtain ⟨j, hj⟩ := hSep.projected_of_shortMovieBand movie lo hi _ _ hwidth hBIn
    ⟨R.in_band.1.trans (hx' movie).1, (hx' movie).2.trans_le R.in_band.2, (hy' movie).1, (hy' movie).2⟩
  let k := movie.succAbove j
  have hExpand := R.transverse_expansion k (Fin.succAbove_ne _ _)
  have hxk := hx' k
  have hyk := hy' k
  change (B.upper k + (clearance : ℤ) ≤ C.lower k) ∨
    (C.upper k + (clearance : ℤ) ≤ B.lower k) at hj
  have hGap' : (1 : ℤ) + (expansion : ℤ) ≤ (clearance : ℤ) := by exact_mod_cast hGap
  rcases hj with h | h <;> omega

end ContinuousRectangleTilings

end

/-! Reserve the actual processor interval among the bounded physical events. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

/-- A sufficiently long middle admits a periodic collector band with
only stationary bounded footprints. Its projected balance follows
from the exact original charge, and the band is clear of run windows. -/
theorem exists_directionalCollectorInterval_with_rightSlack {P : Finset (Box 4)} {ι β : Type*}
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M : ℕ+) (minimum bound clearance : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval) (bottom top padding maxWidth length gap : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length) :
    let start := A.lower movie + (bottom : ℤ)
    let finish := A.upper movie - (top : ℤ)
    (∀ C ∈ bands, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧ (band C).width ≤ maxWidth) →
    (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = A.lower movie then (band C).lower = start
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = A.upper movie then (band C).upper = finish
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper)) →
    (∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ A.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ A.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) →
    ((((bands.card + 1) * ((length + maxWidth + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
    ∃ lo : ℤ, ∃ J : Finset ι,
      start ≤ lo ∧ lo + (length : ℤ) + (gap : ℤ) ≤ finish ∧
      lo ≡ start [ZMOD (M : ℤ)] ∧ lo + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      (∀ C ∈ bands, lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band C) ∨
        runBandUpper A movie top (band C) + (gap : ℤ) ≤ lo) ∧
      J ⊆ I ∧ (∀ p ∈ J, (kind p).isBaseRun = false) ∧
      (∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
        (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J)) ∧
      ((J : Set ι).Pairwise fun p q =>
        (projectedLatticeBox (hole p) movie).SeparatedBy (projectedLatticeBox (hole q) movie) (clearance : ℤ)) ∧
      (let base := (projectedLatticeBox A movie).finsetCells
       let physical := J.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)
       let whole := A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)
       extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
       finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0) := by
  classical
  intro start finish hBands hRuns hEnds hWide
  obtain ⟨lo, hLo, hRightSlack, hPL, hPU, hClear⟩ := exists_freePeriodicMovieInterval_with_rightSlack M bands band
    start finish length maxWidth gap hPeriod (fun C hC => (hBands C hC).2.2) hWide
  have hHi : lo + (length : ℤ) ≤ finish := by omega
  have hPos : lo < lo + (length : ℤ) := by exact lt_add_of_pos_right _ (by exact_mod_cast hLength)
  have hLow : A.lower movie ≤ start := by dsimp only [start]; omega
  have hUp : finish ≤ A.upper movie := by dsimp only [finish]; omega
  have hExtend (C : β) (hC : C ∈ bands) :
      lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band C) ∨
      runBandUpper A movie top (band C) + (gap : ℤ) ≤ lo := by
    rcases hClear C hC with h | h
    · have hn : (band C).lower ≠ A.lower movie + (bottom : ℤ) := by
        change (band C).lower ≠ start
        omega
      exact Or.inl (by simpa only [runBandLower, if_neg hn] using h)
    · have hn : (band C).upper ≠ A.upper movie - (top : ℤ) := by
        change (band C).upper ≠ finish
        omega
      exact Or.inr (by simpa only [runBandUpper, if_neg hn] using h)
  let time (p : ι) : EventInterval :=
    if hp : p ∈ I then (hole p).movieInterval movie ((hGeom p hp).nested movie).2.1 else EventInterval.point 0
  have hTime (p : ι) (hp : p ∈ I) : (time p).lower = (hole p).lower movie ∧
      (time p).upper = (hole p).upper movie := by simp [time, hp, HalfOpenLatticeBox.movieInterval]
  let J := I.filter fun p => (kind p).isBaseRun = false ∧ (hole p).lower movie ≤ lo ∧ lo < (hole p).upper movie
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have hKind (p : ι) (hp : p ∈ J) : (kind p).isBaseRun = false := (Finset.mem_filter.mp hp).2.1
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ) (hz : lo ≤ z) (hz' : z < lo + (length : ℤ)) :
      ((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J := by
    have h1 (q : ι) (hq : q ∈ I) (hRun : (kind q).isBaseRun = true) := hRuns q hq hRun
    have hr := active_iff_of_clearMovieInterval I (fun p => (kind p).isBaseRun) time bands band
      (A.lower movie) (A.upper movie) start finish lo (lo + (length : ℤ)) padding
      ⟨hLow, hLo, hPos, hHi, hUp⟩
      (fun C hC => (hClear C hC).elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (fun q hq hr => by simpa only [(hTime q hq).1, (hTime q hq).2] using h1 q hq hr)
      (fun q hq hr => by simpa only [(hTime q hq).1, (hTime q hq).2] using hEnds q hq hr) p hp z ⟨hz, hz'⟩
    simpa only [(hTime p hp).1, (hTime p hp).2, J, Finset.mem_filter, hp, true_and] using hr
  have hPair : (J : Set ι).Pairwise fun p q =>
      (projectedLatticeBox (hole p) movie).SeparatedBy (projectedLatticeBox (hole q) movie) (clearance : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj⟩ := hSep (hJ hp) (hJ hq) hn
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have h₁ := (hFixed p (hJ hp) lo le_rfl hPos).mpr hp
      have h₂ := (hFixed q (hJ hq) lo le_rfl hPos).mpr hq
      have hg : (0 : ℤ) ≤ clearance := Int.natCast_nonneg _
      rcases hj with h | h <;> omega
    · exact ⟨j, hj⟩
  obtain ⟨hExact, _, hNeutral⟩ := stationaryMovieInterval_exact A I hole movie lo length J hJ hLength
    ⟨hLow.trans hLo, hHi.trans hUp⟩ hFixed hZero
  exact ⟨lo, J, hLo, hRightSlack, hPL, hPU, hExtend, hJ, hKind, hFixed, hPair, hExact, hNeutral⟩



end ContinuousRectangleTilings

end

/-!
# Literal chronological cells of the actual movie cut grid

Increasing actual cut levels give a bounded finite chronology. Every
reserved event or collector interval is retained whole, and every cell
has its literal periodic height and adjacent physical endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)



























end LiteralMovieChronology





theorem exists_literalMovieChronology_of_bands {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (start finish : ℤ) (M : ℕ+)
    (hOrder : start ≤ finish) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q => (band p).Separated (band q)) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 1 ∧ ∀ p ∈ I, ∃ k < C.count, C.cell k = band p := by
  apply exists_literalMovieChronology_of_nonoverlapping_bands I band start finish M hOrder hFinish hBand hPhase
  intro p hp q hq hne
  rcases hApart hp hq hne with h | h
  · exact Or.inl h.le
  · exact Or.inr h.le

end ContinuousRectangleTilings

end

/-! Allocate and restore every scheduled literal long-run reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
noncomputable section

namespace ContinuousRectangleTilings





/-- The checked per-axis wrapper supplies both the literal cells and
the geometry used by every adjacent cap or band. -/
theorem TwoAxisCondition.exists_scheduledRunPacket {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
      ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
      Nonempty (ScheduledRunPacket P A B movie normal M bottom top (bound + 2 * basePadding + M) a K band) := by
  obtain ⟨D, hD, original⟩ := hP.exists_scheduled_directionalRunWrapper_four movie normal hne
  refine ⟨D, hD, ?_⟩
  intro M hM hThreshold
  obtain ⟨minimum, padding, a, K, hMin, ha, build⟩ := original M hM hThreshold
  refine ⟨minimum, padding, a, K, hMin, ha, ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hB hWide bottom top band hStart hEnd hLo hHi
  obtain ⟨W, r, port, hA, hIn, hL, hU, hNL, hNU, hPeriod, hWidth, hR, hPort, hSep, hDisj, hSub, hTile⟩ :=
    build basePadding margin bound clearance hPad hClear A B hB hWide bottom top band hStart hEnd hLo hHi
  have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hStart hEnd hLo hHi
  rw [← hL, ← hU] at hBand
  refine ⟨⟨W, r, port, ⟨hA, hIn, ⟨hL, hU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩, hPeriod, hR, ?_,
    hSep, hDisj, hSub, hTile⟩⟩
  intro p
  simpa only [hL, hU] using hPort p



/-- Every wrapper is disjoint from all other wrappers. With a shared
band this uses the original transverse separation. With different
bands the literal cap-extended windows are disjoint. -/
theorem scheduledRunPacket_pairwise {ι β : Type*} (I : Finset ι) (ordered : List β)
    (assign : ι → β) (band : β → EventInterval) (normal : ι → Fin 4)
    {P : Finset (Box 4)} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M bottom top expansion a K clearance : ℕ)
    (packet : ∀ p, ScheduledRunPacket P A (B p) movie (normal p) M bottom top expansion a K (band (assign p)))
    (hLabel : ∀ p ∈ I, assign p ∈ ordered)
    (hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower))
    (hBand : ∀ C ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
      (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width + bottom + top ≤ clearance)
    (hRoom : 1 + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hSeparation : (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))) :
    (I : Set ι).PairwiseDisjoint fun p => (packet p).reserve.finsetCells := by
  intro p hp q hq hne
  let R := (packet p).geometry
  let S := (packet q).geometry
  have hP := hBand (assign p) (hLabel p hp)
  have hQ := hBand (assign q) (hLabel q hq)
  by_cases he : assign p = assign q
  · have hS : ScheduledRunReserve A (B q) (packet q).reserve movie (normal q) bottom top expansion
        (band (assign p)) := he.symm ▸ S
    obtain ⟨j, hj⟩ := R.projected_separated_sameBand hS (hPos p hp) (hPos q hq) hP.2.2 hRoom
      (hSeparation hp hq hne)
    have h : (packet p).reserve.SeparatedBy (packet q).reserve (1 : ℤ) := ⟨movie.succAbove j, hj⟩
    exact h.disjoint_finsetCells (by decide)
  · have h : (packet p).reserve.SeparatedBy (packet q).reserve (0 : ℤ) := by
      refine ⟨movie, ?_⟩
      rcases distinct_movieBand_order ordered band hOrder (hLabel p hp) (hLabel q hq) he with h | h
      · have hj := runBands_ordered A movie bottom top _ _ hP.2.1 hQ.1 h hP.1 hQ.2.1
        exact Or.inl (by simpa only [add_zero] using R.in_band.2.trans (hj.le.trans S.in_band.1))
      · have hj := runBands_ordered A movie bottom top _ _ hQ.2.1 hP.1 h hQ.1 hP.2.1
        exact Or.inr (by simpa only [add_zero] using S.in_band.2.trans (hj.le.trans R.in_band.1))
    exact h.disjoint_finsetCells le_rfl

namespace ProjectedArray.PositiveArrayStage



end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings

end

/-! One choice of actual wrapper thresholds for all three long base axes. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings





/-- The finite set of possible long directions gives one minimum,
event padding and port budget, all chosen before the physical count
and the bounded side catalogue. -/
theorem TwoAxisCondition.exists_uniform_scheduledRunPackets_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
    ∀ normal : TransverseMovieAxis movie, ∀ basePadding margin bound clearance : ℕ,
      padding ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal.val normal.property) →
      (∀ j ≠ normal.val, (bound : ℤ) < A.upper j - A.lower j) →
      ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
      Nonempty (ScheduledRunPacket P A B movie normal.val M bottom top (bound + 2 * basePadding + M) a K band) := by
  classical
  let sample : TransverseMovieAxis movie := ⟨movie.succAbove 0, Fin.succAbove_ne _ _⟩
  have h (j : TransverseMovieAxis movie) := hP.exists_scheduledRunPacket movie j.val j.property
  choose threshold hThreshold derive using h
  let choices : Finset (TransverseMovieAxis movie) := Finset.univ
  refine ⟨choices.sup threshold, (hThreshold sample).trans_le (Finset.le_sup (Finset.mem_univ sample)), ?_⟩
  intro M hM hGuard
  have hGate (j : TransverseMovieAxis movie) : threshold j ≤ (M : ℕ) :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ j)).trans hGuard
  choose g p side count hg ha build using fun j => derive j M hM (hGate j)
  let minimum := choices.sup g
  let padding := choices.sup p
  let K := choices.sup count
  let sizes := choices.image side
  have hSizes : sizes.Nonempty := ⟨side sample, Finset.mem_image_of_mem side (Finset.mem_univ sample)⟩
  let a := sizes.min' hSizes
  have hMin (j : TransverseMovieAxis movie) : g j ≤ minimum := Finset.le_sup (Finset.mem_univ j)
  have hPad (j : TransverseMovieAxis movie) : p j ≤ padding := Finset.le_sup (Finset.mem_univ j)
  have hK (j : TransverseMovieAxis movie) : count j ≤ K := Finset.le_sup (Finset.mem_univ j)
  have hA (j : TransverseMovieAxis movie) : a ≤ side j :=
    sizes.min'_le (side j) (Finset.mem_image_of_mem side (Finset.mem_univ j))
  have hPos : 0 < a := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change 0 < sizes.min' hSizes
    rw [← he]
    exact ha j
  refine ⟨minimum, padding, a, K, (hg sample).trans_le (hMin sample), hPos, ?_⟩
  intro j basePadding margin bound clearance hPadd hClear A B hG hWide bottom top band hL hU hBL hBU
  have hPadCast : (p j : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr (hPad j)
  have hLower : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (p j : ℤ) ≤ B.lower movie := by
    by_cases he : B.lower movie = A.lower movie
    · simpa only [if_pos he] using hBL
    · rw [if_neg he] at hBL ⊢
      omega
  have hUpper : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (p j : ℤ) ≤ band.upper := by
    by_cases he : B.upper movie = A.upper movie
    · simpa only [if_pos he] using hBU
    · rw [if_neg he] at hBU ⊢
      omega
  obtain ⟨R⟩ := build j basePadding margin bound clearance ((hPad j).trans hPadd) hClear A B
    (hG.weaken (hMin j) le_rfl le_rfl) hWide bottom top band hL hU hLower hUpper
  exact ⟨R.weaken (hA j) (hK j)⟩

end ContinuousRectangleTilings

end

/-! Select the actual run packets on the physical event schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings









/-- Assign every actual long physical hole to its scheduled band and
build all its wrapper packets. The reserve family is jointly disjoint
and each reserve avoids every other literal physical hole. -/
theorem TwoAxisCondition.exists_allocatedScheduledRuns_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
    ∀ {ι β : Type} (I : Finset ι) (ordered : List β)
      (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
      (bottom top basePadding margin bound widthLimit clearance : ℕ) (band : β → EventInterval),
      padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      widthLimit + bottom + top ≤ clearance →
      1 + 2 * (bound + 2 * basePadding + (M : ℕ)) ≤ clearance →
      (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
      ordered.Pairwise (fun C D => (band C).upper < (band D).lower) →
      (∀ C ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
        (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width ≤ widthLimit) →
      (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ ordered,
        (if (B p).lower movie = A.lower movie then (band C).lower = A.lower movie + (bottom : ℤ)
          else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
        (if (B p).upper movie = A.upper movie then (band C).upper = A.upper movie - (top : ℤ)
          else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) →
      ∃ (assign : PhysicalRunIndex I kind → β)
        (packet : ∀ p : PhysicalRunIndex I kind,
          ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top
            (bound + 2 * basePadding + M) a K (band (assign p))),
        (∀ p, assign p ∈ ordered) ∧
        Pairwise (fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells) ∧
        (∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells) := by
  classical
  obtain ⟨D, hD, make⟩ := hP.exists_uniform_scheduledRunPackets_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, padding, a, K, hMin, ha, make⟩ := make M hM hDM
  refine ⟨minimum, padding, a, K, hMin, ha, ?_⟩
  intro ι β I ordered A B kind bottom top basePadding margin bound widthLimit clearance band
    hPad hClear hShort hSpace hWide hHoles hPair hOrder hBand hRun
  let X := PhysicalRunIndex I kind
  let expansion := bound + 2 * basePadding + (M : ℕ)
  have hLocal (p : X) := hRun p.val p.property.1 p.property.2
  choose assign hLabel hStart hFinish using hLocal
  have hPacket (p : X) :
      Nonempty (ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top
        expansion a K (band (assign p))) := by
    have hGeom := hHoles p.val p.property.1
    rw [physicalRunAxis_kind p] at hGeom
    exact make (physicalRunAxis p) basePadding margin bound clearance hPad hClear A (B p.val) hGeom
      (fun j _ => hWide j) bottom top (band (assign p)) (hBand _ (hLabel p)).1
      (hBand _ (hLabel p)).2.1 (hStart p) (hFinish p)
  let packet (p : X) := Classical.choice (hPacket p)
  let selected := I.filter (fun p => (kind p).isBaseRun = true)
  let embed : ↥selected ↪ X :=
    ⟨fun p => ⟨p.val, Finset.mem_filter.mp p.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : X => x.val) h)⟩
  let runs : Finset X := selected.attach.map embed
  have hAll (p : X) : p ∈ runs := by
    let q : ↥selected :=
      ⟨p.val, Finset.mem_filter.mpr p.property⟩
    exact Finset.mem_map.mpr ⟨q, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hWidth (C : β) (hC : C ∈ ordered) : (band C).width + bottom + top ≤ clearance := by
    have h := (hBand C hC).2.2
    omega
  have hPositive (p : X) : (B p.val).lower movie < (B p.val).upper movie := by
    have h := (hHoles p.val p.property.1).minimum_width movie
    have hMin' : (0 : ℤ) < minimum := by exact_mod_cast hMin
    omega
  have hRooms : 1 + expansion + expansion ≤ clearance := by
    change 1 + 2 * expansion ≤ clearance at hSpace
    omega
  have hDis := scheduledRunPacket_pairwise runs ordered assign band (fun p => (physicalRunAxis p).val)
    A (fun p => B p.val) movie M bottom top expansion a K clearance packet (fun p _ => hLabel p) hOrder
    (fun C hC => ⟨(hBand C hC).1, (hBand C hC).2.1, hWidth C hC⟩) hRooms
    (fun p _ => hPositive p) (fun {p} _ {q} _ hn => hPair p.property.1 q.property.1 (fun h => hn (Subtype.ext h)))
  refine ⟨assign, packet, hLabel, fun {p q} hn => hDis (hAll p) (hAll q) hn, ?_⟩
  intro p q hq hn
  exact (packet p).geometry.avoids_otherHole (hPositive p) (hWidth _ (hLabel p)) (by omega)
    (hPair p.property.1 hq hn)

end ContinuousRectangleTilings

end

/-! Reserve the actual free collector as one cell of the physical movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Adding the actual free collector costs at most two further cuts.
Both the collector and every event band are retained as whole cells. -/
theorem exists_literalMovieChronology_with_collector {ι : Type*} (I : Finset ι)
    (band : ι → EventInterval) (collector : EventInterval) (start finish : ℤ) (M : ℕ+)
    (hOrder : start ≤ finish) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hBand : ∀ p ∈ I, start ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧ (band p).upper ≤ finish)
    (hPhase : ∀ p ∈ I, (band p).lower ≡ start [ZMOD (M : ℤ)] ∧ (band p).upper ≡ start [ZMOD (M : ℤ)])
    (hApart : (I : Set ι).Pairwise fun p q => (band p).Separated (band q))
    (hCollector : start ≤ collector.lower ∧ collector.lower < collector.upper ∧ collector.upper ≤ finish)
    (hCollectorPhase : collector.lower ≡ start [ZMOD (M : ℤ)] ∧ collector.upper ≡ start [ZMOD (M : ℤ)])
    (hClear : ∀ p ∈ I, collector.Separated (band p)) :
    ∃ C : LiteralMovieChronology start finish M,
      C.count ≤ 2 * I.card + 3 ∧
      (∀ p ∈ I, ∃ k < C.count, C.cell k = band p) ∧
      ∃ k < C.count, C.cell k = collector := by
  let J : Finset (Option ι) := insert none (I.image some)
  let extended : Option ι → EventInterval := fun p => p.elim collector band
  have hSome (p : ι) : some p ∈ J ↔ p ∈ I := by simp [J]
  have hNone : (none : Option ι) ∈ J := Finset.mem_insert_self _ _
  have hB (p : Option ι) (hp : p ∈ J) : start ≤ (extended p).lower ∧
      (extended p).lower < (extended p).upper ∧ (extended p).upper ≤ finish := by
    cases p with
    | none => exact hCollector
    | some p => exact hBand p ((hSome p).mp hp)
  have hP (p : Option ι) (hp : p ∈ J) : (extended p).lower ≡ start [ZMOD (M : ℤ)] ∧
      (extended p).upper ≡ start [ZMOD (M : ℤ)] := by
    cases p with
    | none => exact hCollectorPhase
    | some p => exact hPhase p ((hSome p).mp hp)
  have hA : (J : Set (Option ι)).Pairwise fun p q => (extended p).Separated (extended q) := by
    intro p hp q hq hn
    cases p with
    | none =>
      cases q with
      | none => exact False.elim (hn rfl)
      | some q => exact hClear q ((hSome q).mp hq)
    | some p =>
      cases q with
      | none => exact (hClear p ((hSome p).mp hp)).symm
      | some q => exact hApart ((hSome p).mp hp) ((hSome q).mp hq) (fun he => hn (congrArg some he))
  obtain ⟨C, hN, hRead⟩ := exists_literalMovieChronology_of_bands J extended start finish M
    hOrder hFinish hB hP hA
  have hCard : J.card ≤ I.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  exact ⟨C, by omega, fun p hp => hRead (some p) ((hSome p).mpr hp), hRead none hNone⟩



end ContinuousRectangleTilings

end

/-! Movie heights and finite cut counts fixed before spatial clearances. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem collectorMiddleBudget_sufficient {ι : Type*} (bands : Finset ι)
    (holeCount collectorLength bandWidth gap period : ℕ) (hCount : bands.card ≤ 3 * holeCount) :
    (bands.card + 1) * ((collectorLength + bandWidth + 2 * gap + 1) * period) ≤
      collectorMiddleBudget holeCount collectorLength bandWidth gap period := by
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hCount 1)

theorem collectorMiddleBudget_of_ambient_width {ι : Type*} (bands : Finset ι)
    (holeCount collectorLength bandWidth gap period bottom top : ℕ)
    (outerStart outerFinish : ℤ) (hCount : bands.card ≤ 3 * holeCount)
    (hWide : ((bottom + top + collectorMiddleBudget holeCount collectorLength bandWidth gap period : ℕ) : ℤ) ≤
      outerFinish - outerStart) :
    (((bands.card + 1) * ((collectorLength + bandWidth + 2 * gap + 1) * period) : ℕ) : ℤ) ≤
      (outerFinish - (top : ℤ)) - (outerStart + (bottom : ℤ)) := by
  have hB := Int.ofNat_le.mpr (collectorMiddleBudget_sufficient bands holeCount collectorLength bandWidth gap period hCount)
  simp only [Nat.cast_add] at hWide
  omega

theorem literalMovie_count_of_physical_schedule {start finish : ℤ} {M : ℕ+}
    (C : LiteralMovieChronology start finish M) (eventCount holeCount : ℕ)
    (hEvents : eventCount ≤ 3 * holeCount) (hCells : C.count ≤ 2 * eventCount + 3) :
    C.count ≤ 6 * holeCount + 3 := by omega



end ContinuousRectangleTilings

end

/-! A bounded literal chronology selected from the original physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



/-- The count and time budget are fixed from the physical event count,
collector length and band-width catalogue before using the spatial
clearance. The free interval and its full chronology are then selected
from the original admissible physical holes. -/
theorem exists_actualDirectionalMovieChronology {P : Finset (Box 4)} {ι β : Type*}
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M : ℕ+) (minimum bound clearance : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval)
    (bottom top padding maxWidth length gap countBound : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length) (hGap : 0 < gap)
    (hCount : bands.card ≤ 3 * countBound)
    (hWide : ((bottom + top + collectorMiddleBudget countBound length maxWidth gap M : ℕ) : ℤ) ≤
      A.upper movie - A.lower movie)
    (hFinish : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)])
    (hBands : ∀ p ∈ bands,
      A.lower movie + (bottom : ℤ) ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧
        (band p).upper ≤ A.upper movie - (top : ℤ) ∧ (band p).width ≤ maxWidth)
    (hPhase : ∀ p ∈ bands,
      (band p).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
        (band p).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)])
    (hApart : (bands : Set β).Pairwise fun p q => (band p).Separated (band q))
    (hRuns : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = A.lower movie then (band C).lower = A.lower movie + (bottom : ℤ)
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = A.upper movie then (band C).upper = A.upper movie - (top : ℤ)
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ A.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ A.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) :
    Nonempty (ActualDirectionalMovieChronology P A I hole movie M kind bands band bottom top length gap countBound) := by
  have hMovieWide := collectorMiddleBudget_of_ambient_width bands countBound length maxWidth gap M bottom top
    (A.lower movie) (A.upper movie) hCount hWide
  obtain ⟨lo, J, hLo, hRightSlack, hPL, hPU, hClear, hJ, hKind, hFixed, _, hExact, hNeutral⟩ :=
    exists_directionalCollectorInterval_with_rightSlack A I hole movie M minimum bound clearance kind bands band
      bottom top padding maxWidth length gap hGeom hSep hZero hLength hPeriod
      (fun p hp => ⟨(hBands p hp).1, (hBands p hp).2.2.1, (hBands p hp).2.2.2⟩)
      hRuns hEnds hMovieWide
  have hHi : lo + (length : ℤ) ≤ A.upper movie - (top : ℤ) := by omega
  let collector : EventInterval := ⟨lo, lo + (length : ℤ), le_add_of_nonneg_right (Int.natCast_nonneg _)⟩
  have hRawClear (p : β) (hp : p ∈ bands) : collector.Separated (band p) := by
    have hL : runBandLower A movie bottom (band p) ≤ (band p).lower := by
      unfold runBandLower
      split_ifs <;> have h := (hBands p hp).1 <;> omega
    have hU : (band p).upper ≤ runBandUpper A movie top (band p) := by
      unfold runBandUpper
      split_ifs <;> have h := (hBands p hp).2.2.1 <;> omega
    change lo + (length : ℤ) < (band p).lower ∨ (band p).upper < lo
    rcases hClear p hp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hSpan : A.lower movie + (bottom : ℤ) ≤ A.upper movie - (top : ℤ) :=
    hLo.trans ((le_add_of_nonneg_right (Int.natCast_nonneg _)).trans hHi)
  have hCollectorPositive : lo < lo + (length : ℤ) :=
    lt_add_of_pos_right _ (by exact_mod_cast hLength)
  obtain ⟨C, hN, hEvents, k, hk, hCollector⟩ := exists_literalMovieChronology_with_collector bands band collector
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) M hSpan hFinish
    (fun p hp => ⟨(hBands p hp).1, (hBands p hp).2.1, (hBands p hp).2.2.1⟩)
    hPhase hApart ⟨hLo, hCollectorPositive, hHi⟩ ⟨hPL, hPU⟩ hRawClear
  exact ⟨{
    lo := lo
    active := J
    chronology := C
    count_le := literalMovie_count_of_physical_schedule C bands.card countBound hCount hN
    collector := ⟨k, hk⟩
    collector_lower := congrArg EventInterval.lower hCollector
    collector_upper := congrArg EventInterval.upper hCollector
    event_cells := hEvents
    within := ⟨hLo, hHi⟩
    collector_right_margin := hRightSlack
    lower_phase := hPL
    upper_phase := hPU
    run_clear := hClear
    active_subset := hJ
    active_nonrun := hKind
    active_exact := hFixed
    physical_readback := hExact
    projected_neutral := hNeutral }⟩

end ContinuousRectangleTilings

end

/-! Exact bottom periodic caps with empty literal array interfaces. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical
open ProjectedArray

theorem DirectionalHoleAdmissible.weaken_minimum_and_gap
    {A B : HalfOpenLatticeBox 4} {movie : Fin 4} {M small large B₀ gapSmall gapLarge : ℕ}
    {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M large B₀ gapLarge kind)
    (hMinimum : small ≤ large) (hGap : gapSmall ≤ gapLarge) :
    DirectionalHoleAdmissible A B movie M small B₀ gapSmall kind := by
  have hRequired (j : Fin 4) : kind.requiredGap small gapSmall j ≤ kind.requiredGap large gapLarge j := by
    unfold DirectionalHoleKind.requiredGap
    split
    · exact hMinimum
    · cases kind with
      | bounded => exact hGap
      | movieLong => exact hGap
      | baseRun normal hn =>
        by_cases hj : j = normal
        · simp only [if_pos hj]
          exact hMinimum
        · simp only [if_neg hj]
          exact hGap
  exact ⟨h.nested, fun j => (Int.ofNat_le.mpr hMinimum).trans (h.minimum_width j), h.side_condition,
    fun j => ⟨(h.boundary_gaps j).1.imp id (fun hh => (Int.ofNat_le.mpr (hRequired j)).trans hh),
      (h.boundary_gaps j).2.imp id (fun hh => (Int.ofNat_le.mpr (hRequired j)).trans hh)⟩⟩



namespace ProjectedArray.PositiveArrayStage





end ProjectedArray.PositiveArrayStage



end ContinuousRectangleTilings

end

/-! The real chronology, exact top residue, and run packets are chosen
jointly from the original directional input. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000

noncomputable section

namespace ContinuousRectangleTilings

theorem exists_topCap_of_fixed_bottom (M : ℕ+) (bottom floor needed height : ℕ)
    (hHeight : bottom + floor + (M : ℕ) + needed ≤ height) :
    ∃ top : ℕ, floor ≤ top ∧ top < floor + (M : ℕ) ∧
      bottom + top + needed ≤ height ∧ (M : ℕ) ∣ height - (bottom + top) := by
  let remainder := (height - (bottom + floor)) % (M : ℕ)
  let top := floor + remainder
  have hRem : remainder < (M : ℕ) := Nat.mod_lt _ M.pos
  have hDiv := Nat.mod_add_div (height - (bottom + floor)) (M : ℕ)
  change remainder + (M : ℕ) * ((height - (bottom + floor)) / (M : ℕ)) =
    height - (bottom + floor) at hDiv
  refine ⟨top, Nat.le_add_right _ _, by dsimp [top]; omega, by dsimp [top]; omega, ?_⟩
  refine ⟨(height - (bottom + floor)) / (M : ℕ), ?_⟩
  dsimp only [top]
  omega



theorem TwoAxisCondition.exists_scheduledDirectionalMovie_with_recodingGaps_and_padding_four_p2mProof_7f648af0eb5e
    {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ earlyPadding : ℕ, ∃ runPad a K : ℕ, earlyPadding ≤ runPad ∧ 0 < a ∧
    ∀ bottom topFloor : ℕ, ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ topFloor + (M : ℕ) ≤ g0 ∧
    ∀ (countBound B0 basePadding margin length gap collar : ℕ) (work : ℕ → ℕ),
      runPad ≤ basePadding → collar ≤ gap → (M : ℕ) ∣ collar → 0 < length → (M : ℕ) ∣ length → 0 < gap → Monotone work →
    let maxWidth := eventClusterWorkBound B0 (runPad + collar) M work (3 * countBound)
    let expansion := B0 + 2 * basePadding + (M : ℕ)
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧ B0 + 1 ≤ L ∧
    basePadding + (M : ℕ) + margin ≤ G ∧ maxWidth + bottom + (topFloor + (M : ℕ)) ≤ G ∧
    1 + 2 * expansion ≤ G ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∃ top : ℕ, topFloor ≤ top ∧ top < topFloor + (M : ℕ) ∧
      ∃ S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K,
        S.padding = runPad ∧ S.recodingHeight = collar := by
  obtain ⟨D, hD, allocate⟩ := hP.exists_allocatedScheduledRuns_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM earlyPadding
  obtain ⟨minimum, padding, a, K, hMinimum, hA, allocate⟩ := allocate M hM hDM
  let runPad := max (max 1 earlyPadding) padding
  have hPad : padding ≤ runPad := le_max_right _ _
  have hPadPos : 0 < runPad := Nat.zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨runPad, a, K, (le_max_right _ _).trans (le_max_left _ _), hA, ?_⟩
  intro bottom topFloor
  let upperTop := topFloor + (M : ℕ)
  let g0 := max minimum (max bottom upperTop + runPad + 1)
  have hG0 : max bottom upperTop + runPad + 1 ≤ g0 := le_max_right _ _
  refine ⟨g0, hMinimum.trans_le (le_max_left _ _), ?_, ?_, ?_⟩
  · have h := le_max_left bottom upperTop
    omega
  · have h := le_max_right bottom upperTop
    omega
  intro countBound B0 basePadding margin length gap collar work hBase hCollarGap hCollar hLen hPer hGap hWork maxWidth expansion
  let needed := max (2 * runPad) (collectorMiddleBudget countBound length maxWidth gap M)
  let G := max g0 (max (basePadding + (M : ℕ) + margin)
    (max (maxWidth + bottom + upperTop) (1 + 2 * expansion)))
  let L := max (B0 + 1) (bottom + upperTop + needed)
  have hG0G : g0 ≤ G := le_max_left _ _
  have hPosL : 0 < L := (Nat.zero_lt_succ _).trans_le (le_max_left _ _)
  have hLargeTime : bottom + upperTop + needed ≤ L := le_max_right _ _
  have hClearance : basePadding + (M : ℕ) + margin ≤ G :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hShortBound : maxWidth + bottom + upperTop ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hPair : 1 + 2 * expansion ≤ G := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨G, L, hG0G, hPosL, le_max_left _ _, hClearance, hShortBound, hPair, ?_⟩
  intro ι inst A I B kind hCount hLarge hGeom hSep hZero
  let H := (A.upper movie - A.lower movie).toNat
  have hHL : (L : ℤ) ≤ A.upper movie - A.lower movie := hLarge movie
  have hH : (H : ℤ) = A.upper movie - A.lower movie :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg L).trans hHL)
  have hHL' : L ≤ H := by exact_mod_cast (hH ▸ hHL : (L : ℤ) ≤ (H : ℤ))
  obtain ⟨top, hTop, hTopMax, hRest, hRestPeriod⟩ := exists_topCap_of_fixed_bottom M bottom topFloor needed H
    (by have hh := hLargeTime.trans hHL'; dsimp only [upperTop] at hh; omega)
  have hPhase : (M : ℤ) ∣ (A.upper movie - A.lower movie) - ((bottom + top : ℕ) : ℤ) := by
    rw [← hH, ← Int.ofNat_sub (by omega : bottom + top ≤ H)]
    exact_mod_cast hRestPeriod
  have hNeeded : ((bottom + top + 2 * runPad : ℕ) : ℤ) ≤ A.upper movie - A.lower movie := by
    have h := le_max_left (2 * runPad) (collectorMiddleBudget countBound length maxWidth gap M)
    rw [← hH]
    exact_mod_cast (show bottom + top + 2 * runPad ≤ H by omega)
  have hCnt : max bottom top + runPad ≤ g0 :=
    (Nat.add_le_add_right (max_le_max_left bottom (Nat.le_of_lt hTopMax)) _).trans (by omega)
  obtain ⟨events, clusters, ordered, band, hPart, hCards, hNodup, hOrdered, hRecoding, hBands, hRuns, hEnds⟩ :=
    exists_directionalMovieSchedule_with_clearance A I B movie M kind g0 B0 G bottom top runPad collar countBound work
      hCollar hWork hCount hCnt hNeeded hGeom hPhase
  have hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower) := by
    apply hRecoding.imp
    intro C D h
    omega
  have hBandWidth (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ clusters) :
      A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧ (band C).lower < (band C).upper ∧
        (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width ≤ maxWidth := by
    have h := hBands C hC
    have hw := (band C).width_cast
    have hp : 0 < (band C).width := by have hh := h.2.2.2.2.2; omega
    have hp' : (0 : ℤ) < (band C).width := by exact_mod_cast hp
    exact ⟨h.1, by omega, h.2.1, h.2.2.2.2.1⟩
  have hMem (C : Finset (PhysicalMovieEvent ι)) : C ∈ ordered ↔ C ∈ clusters := by
    rw [← hOrdered, List.mem_toFinset]
  have hBounds (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ ordered) :
      A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
        (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width ≤ maxWidth := by
    have h := hBandWidth C ((hMem C).mp hC)
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  have hSmall : ∀ j, (B0 : ℤ) < A.upper j - A.lower j := by
    intro j
    have h₁ : B0 + 1 ≤ L := le_max_left _ _
    have h₂ := hLarge j
    have h₃ : ((B0 + 1 : ℕ) : ℤ) ≤ L := Int.ofNat_le.mpr h₁
    push_cast at h₃
    omega
  have hShort : maxWidth + bottom + top ≤ G :=
    (Nat.add_le_add_left hTopMax.le _).trans hShortBound
  obtain ⟨assign, packet, hOwner, hDis, hClear⟩ :=
    allocate I ordered A B kind bottom top basePadding margin B0 maxWidth G band (hPad.trans hBase)
      hClearance hShort hPair hSmall (fun p hp => (hGeom p hp).weaken_minimum_and_gap (le_max_left _ _) le_rfl)
      hSep hOrder hBounds (by
        intro p hp hr
        obtain ⟨C, hC, _, hLo, hHi⟩ := hRuns p hp hr
        refine ⟨C, (hMem C).mpr hC, ?_, ?_⟩
        · by_cases he : (B p).lower movie = A.lower movie
          · simpa only [if_pos he] using hLo
          · rw [if_neg he] at hLo ⊢
            have hh : (padding : ℤ) ≤ runPad := Int.ofNat_le.mpr hPad
            omega
        · by_cases he : (B p).upper movie = A.upper movie
          · simpa only [if_pos he] using hHi
          · rw [if_neg he] at hHi ⊢
            have hh : (padding : ℤ) ≤ runPad := Int.ofNat_le.mpr hPad
            omega)
  have hFinish : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hSize : A.upper movie - (top : ℤ) - (A.lower movie + (bottom : ℤ)) =
        (A.upper movie - A.lower movie) - ((bottom + top : ℕ) : ℤ) := by push_cast; ring
    rw [← neg_sub, hSize]
    exact dvd_neg.mpr hPhase
  have hFree : ((bottom + top + collectorMiddleBudget countBound length maxWidth gap M : ℕ) : ℤ) ≤
      A.upper movie - A.lower movie := by
    have h := le_max_right (2 * runPad) (collectorMiddleBudget countBound length maxWidth gap M)
    rw [← hH]
    exact_mod_cast (show bottom + top + collectorMiddleBudget countBound length maxWidth gap M ≤ H by omega)
  obtain ⟨C⟩ := exists_actualDirectionalMovieChronology (P := P) A I B movie M g0 B0 G kind clusters band
    bottom top runPad maxWidth length gap countBound hGeom hSep hZero hLen hPer hGap hCards hFree hFinish
    hBandWidth (fun C hC => ⟨(hBands C hC).2.2.1, (hBands C hC).2.2.2.1⟩)
    (by
      intro C hC V hV hn
      exact distinct_movieBand_order ordered band hOrder ((hMem C).mpr hC) ((hMem V).mpr hV) hn)
    (fun p hp hr => by
      obtain ⟨C, hC, _, hLo, hHi⟩ := hRuns p hp hr
      exact ⟨C, hC, hLo, hHi⟩)
    (by
      intro p hp hr
      constructor
      · intro he
        obtain ⟨C, hC, _, hl, hu⟩ := (hEnds p hp hr).1 he
        exact ⟨C, hC, by omega, by omega⟩
      · intro he
        obtain ⟨C, hC, _, hl, hu⟩ := (hEnds p hp hr).2 he
        exact ⟨C, hC, by omega, by omega⟩)
  exact ⟨top, hTop, hTopMax, ⟨events, clusters, ordered, band, hPart, hCards, hNodup, hOrdered, hOrder,
    hBandWidth, runPad, hPadPos, collar, hCollar, hCollarGap, hRecoding, hRuns, hEnds,
    C, assign, packet, hOwner, hDis, hClear⟩, rfl, rfl⟩





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_scheduledDirectionalMovie_with_recodingGaps_and_padding_four_p2mProof_7f648af0eb5e := @ContinuousRectangleTilings.TwoAxisCondition.exists_scheduledDirectionalMovie_with_recodingGaps_and_padding_four_p2mProof_7f648af0eb5e
