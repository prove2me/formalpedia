-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_scheduledWaitingInventory
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:57:39.38004+00:00
-- url     : https://prove2.me/submissions/6d820812-c0ca-4dfc-b0c3-3cb60b36fd9d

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface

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

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Exact bounded stationary inventory in any genuine gap of the
physical event schedule. Original physical labels are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







/-- Any positive event-free gap has a canonical actual bounded inventory.
The proof derives the projected width, late boundary gaps, separation,
literal full physical reserve, and zero slice charge from the original
admissible source family and its physical event assignments. -/
theorem exists_scheduledWaitingInventory_p2mProof_abe96ec5493b {P : Finset (Box 4)} {ι β : Type}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M minimum bound gap : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval)
    (start finish lo : ℤ) (length padding : ℕ)
    (hLength : 0 < length)
    (hSpan : ambient.lower movie ≤ start ∧ start ≤ lo ∧ lo + (length : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie)
    (hClear : ∀ C ∈ bands, (band C).upper ≤ lo ∨ lo + (length : ℤ) ≤ (band C).lower)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (hole p) movie M minimum bound gap (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (gap : ℤ))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hRuns : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = ambient.lower movie then (band C).lower = start
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = ambient.upper movie then (band C).upper = finish
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ ambient.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ ambient.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) :
    Nonempty (ScheduledWaitingInventory P ambient I hole movie minimum bound gap kind lo length) := by
  classical
  let active := I.filter fun p => (kind p).isBaseRun = false ∧
    (hole p).lower movie ≤ lo ∧ lo < (hole p).upper movie
  have hSubset : active ⊆ I := Finset.filter_subset _ _
  have hKind (p : ι) (hp : p ∈ active) : (kind p).isBaseRun = false :=
    (Finset.mem_filter.mp hp).2.1
  let time (p : ι) := if hp : p ∈ I then (hole p).movieInterval movie ((hGeom p hp).nested movie).2.1
    else EventInterval.point 0
  have hTime (p : ι) (hp : p ∈ I) :
      (time p).lower = (hole p).lower movie ∧ (time p).upper = (hole p).upper movie := by
    simp [time, hp, HalfOpenLatticeBox.movieInterval]
  have hPositive : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (Int.natCast_pos.mpr hLength)
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ) (hz : lo ≤ z) (hz' : z < lo + (length : ℤ)) :
      ((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ active := by
    have h := active_iff_of_clearMovieInterval I (fun p => (kind p).isBaseRun) time bands band
      (ambient.lower movie) (ambient.upper movie) start finish lo (lo + (length : ℤ)) padding
      ⟨hSpan.1, hSpan.2.1, hPositive, hSpan.2.2.1, hSpan.2.2.2⟩ hClear
      (fun p hp hr => by simpa only [(hTime p hp).1, (hTime p hp).2] using hRuns p hp hr)
      (fun p hp hr => by simpa only [(hTime p hp).1, (hTime p hp).2] using hEnds p hp hr)
      p hp z ⟨hz, hz'⟩
    simpa only [(hTime p hp).1, (hTime p hp).2, active, Finset.mem_filter, hp, true_and] using h
  obtain ⟨hResidual, _, hNeutral⟩ := stationaryMovieInterval_exact ambient I hole movie lo length active
    hSubset hLength ⟨hSpan.1.trans hSpan.2.1, hSpan.2.2.1.trans hSpan.2.2.2⟩ hFixed hZero
  refine ⟨{
    active := active
    subset := hSubset
    count_le := Finset.card_le_card hSubset
    nonrun := hKind
    active_iff := hFixed
    nested := fun p hp j => (hGeom p (hSubset hp)).nested (movie.succAbove j)
    width := fun p hp j => ⟨(hGeom p (hSubset hp)).minimum_width (movie.succAbove j),
      (hGeom p (hSubset hp)).projected_width_bound (hKind p hp) j⟩
    lower := ?_
    upper := ?_
    separated := ?_
    reserve_readback := stationaryMovieInterval_reserve_exact ambient I active hole movie lo length hSubset
      (fun p hp => (hGeom p hp).nested) hFixed
    residual_readback := hResidual
    projected_neutral := hNeutral }⟩
  · intro p hp j
    have h := ((hGeom p (hSubset hp)).boundary_gaps (movie.succAbove j)).1
    rw [(kind p).base_gap_of_not_run (hKind p hp) minimum gap j] at h
    exact h
  · intro p hp j
    have h := ((hGeom p (hSubset hp)).boundary_gaps (movie.succAbove j)).2
    rw [(kind p).base_gap_of_not_run (hKind p hp) minimum gap j] at h
    exact h
  · intro p hp q hq hpq
    obtain ⟨j, hj⟩ := hSep (hSubset hp) (hSubset hq) hpq
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have ht₁ := (hFixed p (hSubset hp) lo le_rfl hPositive).mpr hp
      have ht₂ := (hFixed q (hSubset hq) lo le_rfl hPositive).mpr hq
      have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
      rcases hj with h | h <;> omega
    · exact ⟨j, hj⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_scheduledWaitingInventory_p2mProof_abe96ec5493b := @ContinuousRectangleTilings.exists_scheduledWaitingInventory_p2mProof_abe96ec5493b
