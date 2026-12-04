-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_lateBuffered_packets_on_schedule_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:22:56.276315+00:00
-- url     : https://prove2.me/submissions/018a3e2e-a69b-4faf-b3da-23aceb74870e

import Mathlib.Data.Finset.Sort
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
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_41.hex_a5.Def_RectangleTilingsNonspanningRunAllocation
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Theorems.hex_f6.hex_d3.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_lateBufferedRunPackets_four

/-! Literal reservation geometry for the complete family of scheduled runs. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

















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







theorem cell_positive {k : ℕ} (hk : k < C.count) : (C.cell k).lower < (C.cell k).upper := by
  rw [C.cell_lower hk, C.cell_upper hk]
  exact C.increasing k hk



















end LiteralMovieChronology







end ContinuousRectangleTilings

end

set_option autoImplicit false
noncomputable section
namespace ContinuousRectangleTilings
theorem scheduledRunReserve_pairwise {ι β : Type*} (I : Finset ι) (ordered : List β)
    (assign : ι → β) (band : β → EventInterval) (normal : ι → Fin 4)
    (A : HalfOpenLatticeBox 4) (B W : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (bottom top expansion clearance : ℕ)
    (geometry : ∀ p, ScheduledRunReserve A (B p) (W p) movie (normal p) bottom top expansion (band (assign p)))
    (hLabel : ∀ p ∈ I, assign p ∈ ordered)
    (hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower))
    (hBand : ∀ C ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
      (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width + bottom + top ≤ clearance)
    (hRoom : 1 + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hSeparation : (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))) :
    (I : Set ι).PairwiseDisjoint fun p => (W p).finsetCells := by
  intro p hp q hq hne
  let R := geometry p
  let S := geometry q
  have hP := hBand (assign p) (hLabel p hp)
  have hQ := hBand (assign q) (hLabel q hq)
  by_cases he : assign p = assign q
  · have hS : ScheduledRunReserve A (B q) (W q) movie (normal q) bottom top expansion
        (band (assign p)) := he.symm ▸ S
    obtain ⟨j, hj⟩ := R.projected_separated_sameBand hS (hPos p hp) (hPos q hq) hP.2.2 hRoom
      (hSeparation hp hq hne)
    have h : (W p).SeparatedBy (W q) (1 : ℤ) := ⟨movie.succAbove j, hj⟩
    exact h.disjoint_finsetCells (by decide)
  · have h : (W p).SeparatedBy (W q) (0 : ℤ) := by
      refine ⟨movie, ?_⟩
      rcases distinct_movieBand_order ordered band hOrder (hLabel p hp) (hLabel q hq) he with h | h
      · have hj := runBands_ordered A movie bottom top _ _ hP.2.1 hQ.1 h hP.1 hQ.2.1
        exact Or.inl (by simpa only [add_zero] using R.in_band.2.trans (hj.le.trans S.in_band.1))
      · have hj := runBands_ordered A movie bottom top _ _ hQ.2.1 hP.1 h hQ.1 hP.2.1
        exact Or.inr (by simpa only [add_zero] using S.in_band.2.trans (hj.le.trans R.in_band.1))
    exact h.disjoint_finsetCells le_rfl





end ContinuousRectangleTilings

end

/-! The original event/collector chronology determines every run's
inward emission direction before packets are chosen. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



/-- Left bands emit forwards, right bands backwards. The actual
boundary tags force cap-attached runs to face inward automatically. -/
theorem runTowardCollector_allowed
    (A B : HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (start finish lo : ℤ) (length padding : ℕ) (hLength : 0 < length)
    (hWithin : start ≤ lo ∧ lo + (length : ℤ) ≤ finish)
    (hClear : band.upper ≤ lo ∨ lo + (length : ℤ) ≤ band.lower)
    (hLow : if B.lower movie = A.lower movie then band.lower = start
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hHigh : if B.upper movie = A.upper movie then band.upper = finish
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    if runTowardCollector band lo then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie := by
  have hp : (0 : ℤ) < length := Int.natCast_pos.mpr hLength
  by_cases hLeft : band.upper ≤ lo
  · have hDir : runTowardCollector band lo = true := by simp [runTowardCollector, hLeft]
    rw [hDir]
    intro hTop
    rw [if_pos hTop] at hHigh
    omega
  · have hDir : runTowardCollector band lo = false := by simp [runTowardCollector, hLeft]
    rw [hDir]
    intro hBottom
    rw [if_pos hBottom] at hLow
    rcases hClear with h | h <;> omega

theorem runBandLower_le_band (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom : ℕ) (band : EventInterval) :
    runBandLower A movie bottom band ≤ band.lower := by
  unfold runBandLower
  split <;> omega

theorem band_le_runBandUpper (A : HalfOpenLatticeBox 4) (movie : Fin 4) (top : ℕ) (band : EventInterval) :
    band.upper ≤ runBandUpper A movie top band := by
  unfold runBandUpper
  split <;> omega

/-- The checked collector's actual clearance supplies the raw band
dichotomy needed by the orientation selector. -/
theorem ActualDirectionalMovieChronology.run_orientation_allowed
    {P : Finset (Box 4)} {ι β : Type} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bands : Finset β} {band : β → EventInterval}
    {bottom top length gap countBound : ℕ}
    (C : ActualDirectionalMovieChronology P A I B movie M kind bands band bottom top length gap countBound)
    (hLength : 0 < length) (p : ι) (b : β) (hb : b ∈ bands) (padding : ℕ)
    (hLow : if (B p).lower movie = A.lower movie then (band b).lower = A.lower movie + (bottom : ℤ)
      else (band b).lower + (padding : ℤ) ≤ (B p).lower movie)
    (hHigh : if (B p).upper movie = A.upper movie then (band b).upper = A.upper movie - (top : ℤ)
      else (B p).upper movie + (padding : ℤ) ≤ (band b).upper) :
    if runTowardCollector (band b) C.lo then (B p).upper movie ≠ A.upper movie
      else (B p).lower movie ≠ A.lower movie := by
  apply runTowardCollector_allowed A (B p) movie (band b)
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) C.lo length padding hLength C.within
    ?_ hLow hHigh
  rcases C.run_clear b hb with h | h
  · exact Or.inr (by have hl := runBandLower_le_band A movie bottom (band b); omega)
  · exact Or.inl (by have hu := band_le_runBandUpper A movie top (band b); omega)

end ContinuousRectangleTilings

end

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_lateBuffered_packets_on_schedule_four_p2mProof_bb4fd7120d31
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K sideBound : ℕ,
      0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
      (bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ)
      (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
      (basePadding margin bound clearance : ℕ),
    baseMinimum ≤ basePadding → padding ≤ S.padding → basePadding + (M : ℕ) + margin ≤ clearance →
    maxWidth + bottom + top ≤ clearance →
    1 + 2 * (bound + 2 * basePadding + (M : ℕ)) ≤ clearance →
    (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
    (∀ j, 2 * (minimum : ℤ) + 4 * (buffer : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    ∃ packet : ∀ r : PhysicalRunIndex I kind,
      NonspanningOrientedRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a (2 * K) (S.band (S.assign r))
        (runTowardCollector (S.band (S.assign r)) S.time.lo) buffer gapFloor guard sideBound padding,
      Pairwise (fun r s => Disjoint (packet r).reserve.finsetCells (packet s).reserve.finsetCells) ∧
      ∀ r q, q ∈ I → r.val ≠ q → Disjoint (packet r).reserve.finsetCells (B q).finsetCells := by
  classical
  obtain ⟨D, hD, make⟩ := hP.exists_uniform_lateBufferedRunPackets_four movie
  refine ⟨D, hD, fun M hM hD floor => ?_⟩
  obtain ⟨minimum, a, K, sideBound, hMin, hMinFloor, hAFloor, ha, make⟩ :=
    make M hM hD floor
  refine ⟨minimum, a, K, sideBound, hMin, hMinFloor, hAFloor, ha, fun gapFloor => ?_⟩
  obtain ⟨padding, make⟩ := make gapFloor
  refine ⟨padding, fun guard buffer hb => ?_⟩
  obtain ⟨baseMinimum, make⟩ := make guard buffer hb
  refine ⟨baseMinimum, ?_⟩
  intro ι inst A I B kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    basePadding margin bound clearance hBase hEarly hClear hShort hSpace hWide hLong hGeom hSep
  let forward (r : PhysicalRunIndex I kind) := runTowardCollector (S.band (S.assign r)) S.time.lo
  let expansion := bound + 2 * basePadding + (M : ℕ)
  have hPositive (r : PhysicalRunIndex I kind) : (B r.val).lower movie < (B r.val).upper movie := by
    have h := (hGeom r.val r.property.1).minimum_width movie
    have hm : (0 : ℤ) < minimum := Int.natCast_pos.mpr hMin
    omega
  have hLength : 0 < length := by
    have h := S.time.chronology.cell_positive S.time.collector.isLt
    rw [S.time.collector_lower, S.time.collector_upper] at h
    omega
  have hBounds (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧
      (S.band c).upper ≤ A.upper movie - (top : ℤ) ∧ (S.band c).width + bottom + top ≤ clearance := by
    have hc' : c ∈ S.clusters := by rw [← S.order_cover]; exact List.mem_toFinset.mpr hc
    have h := S.band_bounds c hc'
    exact ⟨h.1, h.2.2.1, (Nat.add_le_add_right (Nat.add_le_add_right h.2.2.2 _) _).trans hShort⟩
  have hBuild (r : PhysicalRunIndex I kind) : Nonempty
      (NonspanningOrientedRunPacket P A (B r.val) movie (physicalRunAxis r).val M bottom top
        expansion a (2 * K) (S.band (S.assign r)) (forward r) buffer gapFloor guard sideBound padding) := by
    have hContact := S.run_events_at_assignment hPositive r
    have hRGeom := hGeom r.val r.property.1
    rw [physicalRunAxis_kind r] at hRGeom
    have hLower : if (B r.val).lower movie = A.lower movie then
        (S.band (S.assign r)).lower = A.lower movie + (bottom : ℤ)
        else (S.band (S.assign r)).lower + (padding : ℤ) ≤ (B r.val).lower movie := by
      have h := hContact.2.1
      split_ifs at h ⊢ with he
      · exact h
      · have hp := Int.ofNat_le.mpr hEarly; omega
    have hUpper : if (B r.val).upper movie = A.upper movie then
        (S.band (S.assign r)).upper = A.upper movie - (top : ℤ)
        else (B r.val).upper movie + (padding : ℤ) ≤ (S.band (S.assign r)).upper := by
      have h := hContact.2.2
      split_ifs at h ⊢ with he
      · exact h
      · have hp := Int.ofNat_le.mpr hEarly; omega
    have hOwner : S.assign r ∈ S.clusters := by rw [← S.order_cover]; exact List.mem_toFinset.mpr (S.assigned r)
    exact make (physicalRunAxis r) basePadding margin bound clearance hBase hClear A (B r.val)
      hRGeom hWide (hLong _) bottom top (S.band (S.assign r)) (hBounds _ (S.assigned r)).1
      (hBounds _ (S.assigned r)).2.1 hLower hUpper (forward r)
      (S.time.run_orientation_allowed hLength r.val (S.assign r) hOwner S.padding hContact.2.1 hContact.2.2)
  let packet (r : PhysicalRunIndex I kind) := Classical.choice (hBuild r)
  let runs := physicalRunInventory I kind
  have hAll (r : PhysicalRunIndex I kind) : r ∈ runs := mem_physicalRunInventory r
  have hDis := scheduledRunReserve_pairwise runs S.ordered S.assign S.band (fun r => (physicalRunAxis r).val)
    A (fun r => B r.val) (fun r => (packet r).reserve) movie bottom top expansion clearance
    (fun r => (packet r).geometry) (fun r _ => S.assigned r) S.order_separated hBounds
    (by dsimp only [expansion] at hSpace ⊢; omega)
    (fun r _ => hPositive r)
    (fun r _ s _ hne => hSep r.property.1 s.property.1 (fun h => hne (Subtype.ext h)))
  refine ⟨packet, (fun _ _ hne => hDis (hAll _) (hAll _) hne), ?_⟩
  intro r q hq hrq
  exact (packet r).geometry.avoids_otherHole (hPositive r) (hBounds _ (S.assigned r)).2.2 (by
    change 1 + 2 * expansion ≤ clearance at hSpace
    omega) (hSep r.property.1 hq hrq)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_lateBuffered_packets_on_schedule_four_p2mProof_bb4fd7120d31 := @ContinuousRectangleTilings.TwoAxisCondition.exists_lateBuffered_packets_on_schedule_four_p2mProof_bb4fd7120d31
