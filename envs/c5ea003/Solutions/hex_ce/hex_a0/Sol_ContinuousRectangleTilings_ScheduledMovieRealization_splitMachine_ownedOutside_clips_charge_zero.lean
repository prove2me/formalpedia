-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.splitMachine_ownedOutside_clips_charge_zero
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:02:08.35193+00:00
-- url     : https://prove2.me/submissions/720182f5-1d37-4080-86b8-7638c6260e62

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_e2.hex_51.Def_RectangleTilingsLiteralMovieParameters
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_f9.hex_32.Thm_ContinuousRectangleTilings_literalFreeInterval_outer_balance

/-!
# Finite tilings of coordinatewise multiples of one box

Restrict the exact periodic quotient-and-offset partition to the indices
of a finite rectangle. The resulting copies are original palette tiles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

























theorem finiteRegionCharge_eq_zero_of_multipleGrid {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (R : ↥P) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    finiteRegionCharge P B.finsetCells = 0 := by
  obtain ⟨T, _, hdisj, hcover⟩ := exists_multipleGridTiling B R hordered hdvd
  rw [← hcover]
  exact finiteRegionCharge_tile_union T hdisj

end ContinuousRectangleTilings

end

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary



theorem PhaseMatched.shiftHeight_left {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hH : M ∣ H) : PhaseMatched M (A.shiftHeight H) B := by
  refine ⟨h.1, fun p hp => ?_⟩
  have h0 : Nat.ModEq M H 0 := (Nat.modEq_zero_iff_dvd).mpr hH
  simpa only [ArrayBoundary.shiftHeight, zero_add] using h0.add (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage





end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Exact zero-phase interfaces and the three-stage array movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary





end ArrayBoundary

namespace PositiveArrayStage







/-- The first and third stages handle the neutral rows and the middle
performs all individual updates. The output support is exactly the final
stage's literal tail after the accumulated time shift. -/
theorem append_parallelMovie {A₁ B₁ A₂ B₂ A₃ B₃ : ArrayBoundary P movie scale}
    {R₁ R₂ R₃ : Finset (Site 4)} {start : ℤ} {H K L M : ℕ}
    (first : PositiveArrayStage base A₁ B₁ R₁ start H)
    (updates : PositiveArrayStage base A₂ B₂ R₂ (start + (H : ℤ)) K)
    (last : PositiveArrayStage base A₃ B₃ R₃ (start + ((H + K : ℕ) : ℤ)) L)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ M) (hH : M ∣ H) (hK : M ∣ K)
    (hFirst : ArrayBoundary.PhaseMatched M B₁ A₂) (hLast : ArrayBoundary.PhaseMatched M B₂ A₃) :
    PositiveArrayStage base A₁ (B₃.shiftHeight (H + K)) ((R₁ ∪ R₂) ∪ R₃) start (H + K + L) := by
  exact (first.append updates hM hH hFirst).append last hM (dvd_add hH hK) (hLast.shiftHeight_left hH)

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! The two emitting ends of the array machine can enclose a longer
periodic middle, whose array updates occupy only their original tracks. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



namespace ParallelArrayMovieParts

variable {M : ℕ+} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {F G : Finset (Site 4)}
  {start : ℤ} {H middleHeight : ℕ}

/-- Replace only the physical middle. The same literal join keys still
connect to both outward array stages. -/
theorem replace_middle (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) (reserve : Finset (Site 4))
    (stage : PositiveArrayStage base X.middleInput
      (X.middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.updated))
      reserve (start + (H : ℤ)) middleHeight) :
    PositiveArrayStage base A B ((F ∪ reserve) ∪ G) start (H + middleHeight + H) := by
  rw [← X.output_eq]
  exact X.birthStage.append_parallelMovie stage X.deathStage hM hH hMiddle X.birthJoin X.deathJoin

theorem positive (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) :
    PositiveArrayStage base A B (F ∪ G) start (H + middleHeight + H) := by
  simpa only [Finset.union_empty] using X.replace_middle hM hH hMiddle ∅ X.ordinaryMiddle

end ParallelArrayMovieParts



end ContinuousRectangleTilings.ProjectedArray

/-! Movie heights and finite cut counts fixed before spatial clearances. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings









/-- The real free-interval phase gives a periodic lower outside movie
and puts the entire upper outside movie, including its final cap, on the
same phase. No periodicity is required of the final cap height. -/
theorem literalFreeInterval_phase_data (M : ℕ+) (start lo : ℤ) (bottom length : ℕ)
    (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length)
    (hLo : lo ≡ start + (bottom : ℤ) [ZMOD (M : ℤ)]) (hBound : start ≤ lo) :
    (M : ℕ) ∣ (lo - start).toNat ∧
      lo + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      start + (((lo - start).toNat : ℕ) : ℤ) = lo := by
  have hBZ : (bottom : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hBottom)
  have hLZ : (length : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hLength)
  have hStart : start + (bottom : ℤ) ≡ start [ZMOD (M : ℤ)] := by
    simpa only [add_zero] using (Int.ModEq.refl start).add hBZ
  have hAt : lo ≡ start [ZMOD (M : ℤ)] := hLo.trans hStart
  refine ⟨?_, ?_, ?_⟩
  · apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.modEq_iff_dvd.mp hAt.symm
  · simpa only [add_zero] using hAt.add hLZ
  · rw [Int.toNat_of_nonneg (by omega)]
    omega

end ContinuousRectangleTilings

end

/-! Exact wrapped/raw readback and whole-run restoration for the actual
realization, including arbitrarily oriented interior packets. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical
open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (R : ScheduledMovieRealization S)







theorem runChannels_disjoint_rawPhysical : Disjoint R.rawPhysical R.runChannels := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨r, _, hy⟩ := Finset.mem_biUnion.mp hy
  by_cases he : r.val = p
  · subst p
    exact Finset.disjoint_left.mp (R.packet r).avoids_hole hx hy
  · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp he)
      ((R.packet r).footprint (Finset.mem_union_right _ hy)) hx



end ContinuousRectangleTilings.ScheduledMovieRealization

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



end ContinuousRectangleTilings

end

/-! The exact two outside stages determine the central array charge
comparison even while the complete run reserves are still omitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)







theorem leftHeight_end : A.lower movie + (S.leftHeight : ℤ) = S.time.lo := by
  have h := S.time.within.1
  unfold leftHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem rightHeight_end : S.outsideStart + (S.rightHeight : ℤ) = A.upper movie := by
  have h := S.time.within.2
  unfold outsideStart rightHeight
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem outside_phase_data (hBottom : (M : ℕ) ∣ bottom) (hLength : (M : ℕ) ∣ length) :
    (M : ℕ) ∣ S.leftHeight ∧ S.outsideStart ≡ A.lower movie [ZMOD (M : ℤ)] := by
  have hBound : A.lower movie ≤ S.time.lo := by have h := S.time.within.1; omega
  obtain ⟨h, hStart, _⟩ := literalFreeInterval_phase_data M (A.lower movie) S.time.lo bottom length hBottom
    hLength S.time.lower_phase hBound
  exact ⟨h, hStart⟩





end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! Read true charges before the final phase processors are built. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace ContinuousRectangleTilings

open ProjectedArray

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {physical channels : Finset (Site 4)}
  {start : ℤ} {height : ℕ}

theorem literal_punctured_charge
    (S : PositiveArrayStage base A B (physical ∪ channels) start height)
    (hApart : Disjoint physical channels) :
    finiteRegionCharge P (extrudedRegion movie start height base \ physical) =
      finiteRegionCharge P channels +
        (finiteRegionCharge P (A.below start) + finiteRegionCharge P (B.above start height)) := by
  let full := extrudedRegion movie start height base
  let held := A.below start ∪ B.above start height
  have hSub : channels ∪ held ⊆ full \ physical := by
    intro u hu
    have hPs := (Finset.disjoint_union_left.mp S.reserveDisjoint).1
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_sdiff.mpr ⟨S.reserveSubset (Finset.mem_union_right _ h),
        fun hh => Finset.disjoint_left.mp hApart hh h⟩
    · have hm : held ⊆ full := Finset.union_subset (ArrayBoundary.below_subset S.inputFits start)
        (ArrayBoundary.above_subset S.outputFits start)
      exact Finset.mem_sdiff.mpr ⟨hm h, fun hh => Finset.disjoint_left.mp hPs hh h⟩
  have hZero := S.positive.charge_eq_zero
  change finiteRegionCharge P (full \ ((physical ∪ channels) ∪ held)) = 0 at hZero
  have hPieces : full \ ((physical ∪ channels) ∪ held) = (full \ physical) \ (channels ∪ held) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hPieces, finiteRegionCharge_sdiff_of_subset _ _ _ hSub,
    finiteRegionCharge_union _ _ _ (Finset.disjoint_union_left.mp S.reserveDisjoint).2,
    finiteRegionCharge_union _ _ _ S.boundaryDisjoint] at hZero
  exact sub_eq_zero.mp hZero

end ProjectedArray.PositiveArrayStage



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





end ScheduledDirectionalMovie

end ContinuousRectangleTilings

/-! Compute the true charge of all emitted streams before any central
phase complement is filled. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



private theorem charge_of_wrapped_outside
    {P : Finset (Box 4)} (L R raw wrapped ports : Finset (Site 4))
    (hDis : Disjoint L R) (hSub : raw ⊆ wrapped) (hOutside : wrapped \ raw ⊆ L ∪ R)
    (hQExtra : finiteRegionCharge P (wrapped \ raw) = finiteRegionCharge P ports)
    (hRaw : finiteRegionCharge P (L \ raw) + finiteRegionCharge P (R \ raw) = 0) :
    finiteRegionCharge P (L \ wrapped) + finiteRegionCharge P (R \ wrapped) +
      finiteRegionCharge P ports = 0 := by
  let extra := wrapped \ raw
  let Q := finiteRegionCharge P
  have hExtra : (extra ∩ L) ∪ (extra ∩ R) = extra := by
    ext u
    have h := fun hu : u ∈ extra => hOutside hu
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact (Finset.mem_inter.mp hu).1
      · exact (Finset.mem_inter.mp hu).1
    · intro hu
      rcases Finset.mem_union.mp (h hu) with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, hr⟩)

  have hSplit := (congrArg Q hExtra).symm.trans
    (finiteRegionCharge_union P (extra ∩ L) (extra ∩ R)
      (hDis.mono Finset.inter_subset_right Finset.inter_subset_right))
  change Q extra = Q (extra ∩ L) + Q (extra ∩ R) at hSplit
  have piece (E : Finset (Site 4)) : Q (E \ raw) = Q (E \ wrapped) + Q (extra ∩ E) := by
    have he : (E \ wrapped) ∪ (extra ∩ E) = E \ raw := by
      ext u
      constructor
      · intro hu
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨hu, hwrap⟩ := Finset.mem_sdiff.mp hu
          exact Finset.mem_sdiff.mpr ⟨hu, fun hr => hwrap (hSub hr)⟩
        · obtain ⟨hu, huE⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_sdiff.mpr ⟨huE, (Finset.mem_sdiff.mp hu).2⟩
      · intro hu
        obtain ⟨huE, huRaw⟩ := Finset.mem_sdiff.mp hu
        by_cases h : u ∈ wrapped
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨h, huRaw⟩, huE⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huE, h⟩)
    have hd : Disjoint (E \ wrapped) (extra ∩ E) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1
    exact (congrArg Q he).symm.trans (finiteRegionCharge_union P _ _ hd)
  have reorder {G : Type} [AddCommSemigroup G] (l r x y : G) :
      l + r + (x + y) = (l + x) + (r + y) := add_add_add_comm l r x y
  calc
    Q (L \ wrapped) + Q (R \ wrapped) + Q ports =
        Q (L \ wrapped) + Q (R \ wrapped) +
          (Q (extra ∩ L) + Q (extra ∩ R)) :=
      congrArg (fun t => Q (L \ wrapped) + Q (R \ wrapped) + t)
        (hQExtra.symm.trans hSplit)
    _ = (Q (L \ wrapped) + Q (extra ∩ L)) +
          (Q (R \ wrapped) + Q (extra ∩ R)) := reorder _ _ _ _
    _ = 0 := (congrArg₂ (· + ·) (piece L).symm (piece R).symm).trans hRaw

theorem wrappedOutside_charge_add_runChannels_of_reserves
    (wrapped ports : Finset (Site 4)) (hSubset : S.rawPhysical ⊆ wrapped)
    (hOutside :
      let base := (projectedLatticeBox A movie).finsetCells
      wrapped \ S.rawPhysical ⊆
        extrudedRegion movie (A.lower movie) S.leftHeight base ∪
          extrudedRegion movie S.outsideStart S.rightHeight base)
    (hQExtra : finiteRegionCharge P (wrapped \ S.rawPhysical) = finiteRegionCharge P ports)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    finiteRegionCharge P (L \ wrapped) + finiteRegionCharge P (R \ wrapped) +
      finiteRegionCharge P ports = 0 := by
  intro base L R
  let Q := finiteRegionCharge P
  have hTime := S.time.within
  have hSpan : A.lower movie ≤ S.time.lo ∧ S.time.lo + (length : ℤ) ≤ A.upper movie := ⟨by omega, by omega⟩
  have hRaw := literalFreeInterval_outer_balance A I B movie S.time.lo length S.time.active S.time.active_subset
    hPos hSpan S.time.active_exact hZero (fun R hR => (hM R hR).trans hLength)
  change Q (L \ S.rawPhysical) + Q (R \ S.rawPhysical) = 0 at hRaw
  have hL := S.leftHeight_end
  have hR := S.rightHeight_end
  have hDis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    have hr := ((mem_extrudedRegion _ _ _ _ _).mp hv).1
    change S.outsideStart ≤ u movie at hr
    change u movie < A.lower movie + (S.leftHeight : ℤ) at hl
    unfold outsideStart at hr
    omega
  exact charge_of_wrapped_outside L R S.rawPhysical wrapped ports hDis
    hSubset hOutside hQExtra hRaw



private theorem charge_of_matched_stages {G : Type} [AddCommGroup G]
    (l r s m ao ri mi mo : G) (h : (l + ao) + (r + ri) + s = 0)
    (hL : ao + mi = 0) (hR : mo + ri = 0) (hMid : 0 = m + (mi + mo)) :
    l + r + s + m = 0 := by
  linear_combination (norm := abel) h - hL - hR + hMid.symm

/-- The positive central machine needs only its own neutral raw room.
Array joins account for the boundary charges, so this balance does not
use a tiling of any of the remaining phase complements. -/
theorem sourceCharge_zero_of_outside_and_machine_of_reserves {scale : ℕ}
    (wrapped ports : Finset (Site 4)) (hSubset : S.rawPhysical ⊆ wrapped)
    (hOutside :
      let base := (projectedLatticeBox A movie).finsetCells
      wrapped \ S.rawPhysical ⊆
        extrudedRegion movie (A.lower movie) S.leftHeight base ∪
          extrudedRegion movie S.outsideStart S.rightHeight base)
    (hQExtra : finiteRegionCharge P (wrapped \ S.rawPhysical) = finiteRegionCharge P ports)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0)
    (leftOut rightIn machineIn machineOut : ArrayBoundary P movie scale)
    (leftPorts rightPorts machinePorts : Finset (Site 4))
    (room : Finset (Site 3)) (middleStart : ℤ) (middleHeight : ℕ) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((wrapped ∩ L) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((wrapped ∩ R) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (wrapped ∩ L) leftPorts →
    Disjoint (wrapped ∩ R) rightPorts →
    PositiveArrayStage room machineIn machineOut machinePorts middleStart middleHeight →
    finiteRegionCharge P (extrudedRegion movie middleStart middleHeight room) = 0 →
    finiteRegionCharge P (leftOut.above (A.lower movie) S.leftHeight) +
      finiteRegionCharge P (machineIn.below middleStart) = 0 →
    finiteRegionCharge P (machineOut.above middleStart middleHeight) +
      finiteRegionCharge P (rightIn.below S.outsideStart) = 0 →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P ports +
      finiteRegionCharge P machinePorts = 0 := by
  intro base L R hL hR hDL hDR hMachine hRoom hJoinL hJoinR
  let Q := finiteRegionCharge P
  have hBalance := S.wrappedOutside_charge_add_runChannels_of_reserves wrapped ports hSubset hOutside hQExtra hM hLength hPos hZero
  change Q (L \ wrapped) + Q (R \ wrapped) + Q ports = 0 at hBalance
  have clip (slab physical : Finset (Site 4)) : slab \ (physical ∩ slab) = slab \ physical := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hLeft := hL.literal_punctured_charge hDL
  have hRight := hR.literal_punctured_charge hDR
  have hMiddle : PositiveArrayStage room machineIn machineOut (∅ ∪ machinePorts) middleStart middleHeight := by
    rwa [Finset.empty_union]
  have hMid := hMiddle.literal_punctured_charge (Finset.disjoint_empty_left _)
  simp only [Finset.sdiff_empty, hRoom] at hMid
  change Q (L \ (wrapped ∩ L)) = _ at hLeft
  change Q (R \ (wrapped ∩ R)) = _ at hRight
  rw [clip] at hLeft hRight
  have hEmpty1 : (ArrayBoundary.empty P movie scale).below (A.lower movie) = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hEmpty2 : (ArrayBoundary.empty P movie scale).above S.outsideStart S.rightHeight = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
  have hE : finiteRegionCharge P (∅ : Finset (Site 4)) = 0 := by simp [finiteRegionCharge]
  rw [hEmpty1, hE, zero_add] at hLeft
  rw [hEmpty2, hE, add_zero] at hRight
  rw [hLeft, hRight] at hBalance
  exact charge_of_matched_stages _ _ _ _ _ _ _ _ hBalance hJoinL hJoinR hMid



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual complete run shells account for their exact positive
replacement and lie outside the stationary collector. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem ScheduledRunPortPacket.reserve_difference_charge_eq_ports
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band) :
    finiteRegionCharge P (R.reserve.finsetCells \ B.finsetCells) = finiteRegionCharge P R.ports := by
  have hSub : R.ports ⊆ R.reserve.finsetCells \ B.finsetCells := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨R.footprint (Finset.mem_union_right _ hu),
      fun hb => Finset.disjoint_left.mp R.avoids_hole hb hu⟩
  have hZ := R.positive.charge_eq_zero
  change finiteRegionCharge P (R.reserve.finsetCells \ (B.finsetCells ∪ R.ports)) = 0 at hZ
  have hPieces : R.reserve.finsetCells \ (B.finsetCells ∪ R.ports) =
      (R.reserve.finsetCells \ B.finsetCells) \ R.ports := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hPieces, finiteRegionCharge_sdiff_of_subset _ _ _ hSub] at hZ
  exact sub_eq_zero.mp hZ

namespace ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

theorem reserve_difference_cells :
    R.wrappedPhysical \ R.rawPhysical =
      (physicalRunInventory I kind).biUnion (fun p => (R.packet p).reserve.finsetCells \ (B p.val).finsetCells) := by
  ext u
  simp only [wrappedPhysical, rawPhysical, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, hRaw⟩
    cases hr : (kind p).isBaseRun
    · exact False.elim (hRaw ⟨p, hp, R.physicalBox_eq_native p hr ▸ hu⟩)
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : R.physicalBox p = (R.packet r).reserve := R.physicalBox_eq_run r
      rw [he] at hu
      exact ⟨r, mem_physicalRunInventory r, hu, fun hb => hRaw ⟨p, hp, hb⟩⟩
  · rintro ⟨r, _, hu, hHole⟩
    have he : R.physicalBox r.val = (R.packet r).reserve := R.physicalBox_eq_run r
    refine ⟨⟨r.val, r.property.1, he.symm ▸ hu⟩, ?_⟩
    rintro ⟨p, hp, hb⟩
    by_cases h : r.val = p
    · exact hHole (h.symm ▸ hb)
    · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp h) hu hb

theorem reserve_difference_charge_eq_runChannels :
    finiteRegionCharge P (R.wrappedPhysical \ R.rawPhysical) = finiteRegionCharge P R.runChannels := by
  rw [R.reserve_difference_cells]
  let runs := physicalRunInventory I kind
  let diff (p : PhysicalRunIndex I kind) := (R.packet p).reserve.finsetCells \ (B p.val).finsetCells
  have hDiff : finiteRegionCharge P (runs.biUnion diff) = ∑ p ∈ runs, finiteRegionCharge P (diff p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (R.run_disjoint hn).mono Finset.sdiff_subset Finset.sdiff_subset)
  have hPorts : finiteRegionCharge P R.runChannels = ∑ p ∈ runs, finiteRegionCharge P (R.packet p).ports := by
    unfold finiteRegionCharge runChannels
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (R.run_disjoint hn).mono (fun _ hu => (R.packet _).footprint (Finset.mem_union_right _ hu))
        (fun _ hu => (R.packet _).footprint (Finset.mem_union_right _ hu)))
  rw [hDiff, hPorts]
  exact Finset.sum_congr rfl (fun p _ => (R.packet p).reserve_difference_charge_eq_ports)

theorem reserveDifference_subset_outside :
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical \ R.rawPhysical ⊆
      extrudedRegion movie (A.lower movie) S.leftHeight base ∪
        extrudedRegion movie S.outsideStart S.rightHeight base := by
  intro base
  rw [R.reserve_difference_cells]
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  let packet := R.packet p
  have hReserve := Finset.mem_sdiff.mp hu |>.1
  have hU := (packet.reserve.mem_finsetCells_iff u).mp hReserve movie
  have hIn := (mem_literalMovie_ambient A movie u).mp (packet.geometry.in_ambient.finsetCells_subset hReserve)
  have hOwner := S.assigned p
  rw [← List.mem_toFinset, S.order_cover] at hOwner
  have hLeft := S.leftHeight_end
  have hRight := S.rightHeight_end
  have hW := packet.geometry.in_band
  change _ ≤ packet.reserve.lower movie ∧ packet.reserve.upper movie ≤ _ at hW
  rcases S.time.run_clear (S.assign p) hOwner with h | h
  · apply Finset.mem_union_right
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨?_, hRight.symm ▸ hIn.2.1, hIn.2.2⟩
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  · apply Finset.mem_union_left
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hIn.1, hLeft.symm ▸ (show u movie < S.time.lo by omega), hIn.2.2⟩

theorem sourceCharge_zero_of_outside_and_machine {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (leftOut rightIn machineIn machineOut : ArrayBoundary P movie scale)
    (leftPorts rightPorts machinePorts : Finset (Site 4))
    (room : Finset (Site 3)) (middleStart : ℤ) (middleHeight : ℕ) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((R.wrappedPhysical ∩ L) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((R.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (R.wrappedPhysical ∩ L) leftPorts →
    Disjoint (R.wrappedPhysical ∩ slabR) rightPorts →
    PositiveArrayStage room machineIn machineOut machinePorts middleStart middleHeight →
    finiteRegionCharge P (extrudedRegion movie middleStart middleHeight room) = 0 →
    finiteRegionCharge P (leftOut.above (A.lower movie) S.leftHeight) +
      finiteRegionCharge P (machineIn.below middleStart) = 0 →
    finiteRegionCharge P (machineOut.above middleStart middleHeight) +
      finiteRegionCharge P (rightIn.below S.outsideStart) = 0 →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P R.runChannels +
      finiteRegionCharge P machinePorts = 0 := by
  exact S.sourceCharge_zero_of_outside_and_machine_of_reserves R.wrappedPhysical R.runChannels
    R.raw_subset_wrapped R.reserveDifference_subset_outside R.reserve_difference_charge_eq_runChannels
    hM hLength hPos hZero leftOut rightIn machineIn machineOut leftPorts rightPorts machinePorts room
    middleStart middleHeight

end ScheduledMovieRealization

end ContinuousRectangleTilings

/-! The exact array join can include an arbitrary intervening
period-multiple time interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem above_append_wait (A : ArrayBoundary P movie scale) (start : ℤ) (height wait : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    A.above start (height + wait) =
      A.above start height ∪ extrudedRegion movie (start + (height : ℤ)) wait A.footprintSupport := by
  let footprints (p : ArrayCarrier P) := (arrayFootprint movie (A.atom p) scale).finsetCells
  have hPart (p : ArrayCarrier P) (hp : p ∈ A.carriers) :
      extrudedRegion movie (start + (A.height p : ℤ)) (height + wait - A.height p) (footprints p) =
        extrudedRegion movie (start + (A.height p : ℤ)) (height - A.height p) (footprints p) ∪
          extrudedRegion movie (start + (height : ℤ)) wait (footprints p) := by
    have hh := hFit p hp
    have hEq : start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ) = start + (height : ℤ) := by
      rw [Nat.cast_sub hh]
      ring
    rw [show height + wait - A.height p = height - A.height p + wait by omega]
    have h := (extrudedRegion_append movie (footprints p) (start + (A.height p : ℤ)) (height - A.height p) wait).2
    rw [hEq] at h
    exact h.symm
  change (A.carriers.biUnion fun p => extrudedRegion movie (start + (A.height p : ℤ))
      (height + wait - A.height p) (footprints p)) =
    (A.carriers.biUnion fun p => extrudedRegion movie (start + (A.height p : ℤ))
      (height - A.height p) (footprints p)) ∪
      extrudedRegion movie (start + (height : ℤ)) wait (A.carriers.biUnion footprints)
  rw [extrudedRegion_biUnion]
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    rw [hPart p hp] at hu
    exact (Finset.mem_union.mp hu).imp (fun h => ⟨p, hp, h⟩) (fun h => ⟨p, hp, h⟩)
  · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact ⟨p, hp, by rw [hPart p hp]; exact Finset.mem_union_left _ hu⟩
    · exact ⟨p, hp, by rw [hPart p hp]; exact Finset.mem_union_right _ hu⟩

theorem whole_columns_periodic_positive (A : ArrayBoundary P movie scale) (M wait : ℕ) (start : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hWait : M ∣ wait) :
    FiniteRegionTiling P (extrudedRegion movie start wait A.footprintSupport) := by
  change FiniteRegionTiling P (extrudedRegion movie start wait
    (A.carriers.biUnion fun p => (arrayFootprint movie (A.atom p) scale).finsetCells))
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro p hp q hq hn
    exact extrudedRegion_disjoint movie start wait (A.disjoint hp hq hn)
  · intro p hp
    rw [extrudedRegion_box]
    exact arrayPeriodicJoin_positive M movie (A.atom p) scale start wait
      (hM p.1.val p.1.property) hWait

theorem PhaseMatched.join_charge_across_periodic_wait {M height wait : ℕ}
    {A B : ArrayBoundary P movie scale} (h : A.PhaseMatched M B) (start : ℤ)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ M) (hH : M ∣ height) (hWait : M ∣ wait)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    finiteRegionCharge P (A.above start height) +
      finiteRegionCharge P (B.below (start + ((height + wait : ℕ) : ℤ))) = 0 := by
  let cut := start + (height : ℤ)
  let finish := start + ((height + wait : ℕ) : ℤ)
  let tail := A.above start height
  let gap := extrudedRegion movie cut wait A.footprintSupport
  let head := B.below finish
  have hJoin := h.join_positive hM (dvd_add hH hWait) (fun p hp => (hFit p hp).trans (Nat.le_add_right _ _)) start
  rw [A.above_append_wait start height wait hFit] at hJoin
  have hTail : tail ⊆ extrudedRegion movie start height A.footprintSupport := by
    apply above_subset (start := start)
    intro p hp
    refine ⟨hFit p hp, ?_⟩
    change _ ⊆ A.carriers.biUnion (fun q => (arrayFootprint movie (A.atom q) scale).finsetCells)
    exact Finset.subset_biUnion_of_mem (fun q => (arrayFootprint movie (A.atom q) scale).finsetCells) hp
  have hTG : Disjoint tail gap :=
    (extrudedRegion_append movie A.footprintSupport start height wait).1.mono_left hTail
  have hAll : Disjoint (tail ∪ gap) head := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    have hl := ((mem_extrudedRegion _ _ _ _ _).mp hv).1
    change finish ≤ u movie at hl
    rcases Finset.mem_union.mp hu with hu | hu
    · have hh := ((mem_extrudedRegion _ _ _ _ _).mp (hTail hu)).2.1
      unfold finish at hl
      push_cast at hl
      omega
    · have hh := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
      change u movie < cut + (wait : ℤ) at hh
      unfold cut at hh
      unfold finish at hl
      push_cast at hl
      omega
  have hQ := hJoin.charge_eq_zero
  change finiteRegionCharge P ((tail ∪ gap) ∪ head) = 0 at hQ
  have hGap := (A.whole_columns_periodic_positive M wait cut hM hWait).charge_eq_zero
  change finiteRegionCharge P gap = 0 at hGap
  rw [finiteRegionCharge_union _ _ _ hAll, finiteRegionCharge_union _ _ _ hTG, hGap, add_zero] at hQ
  exact hQ

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

/-! The untouched machine room and the two exact array interfaces have
zero full charge, including when a periodic delay separates the stages. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ContinuousRectangleTilings.ProjectedArray

theorem periodicMachineRoom_charge_zero {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (room : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
    (ho : ∀ j, room.lower j ≤ room.upper j)
    (hp : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) (hh : (M : ℕ) ∣ height) :
    finiteRegionCharge P (extrudedRegion movie start height room.finsetCells) = 0 := by
  obtain ⟨T, hT, _, _⟩ := hP 0 1 (by decide) 2 2 Nat.prime_two Nat.prime_two
  rw [extrudedRegion_box]
  apply finiteRegionCharge_eq_zero_of_multipleGrid _ ⟨T, hT⟩ (extrudedBox_ordered _ _ _ _ ho)
  intro j
  have hd := Int.natCast_dvd_natCast.mpr (hM T hT j)
  apply hd.trans
  by_cases hj : j = movie
  · subst j
    simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hh
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hp k



end ContinuousRectangleTilings.ProjectedArray

/-! The split machine's actual two boundary matches account for the
entire original source inventory, including the already reserved run ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top H mid gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound
    maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem splitMachine_all_source_charge_zero {scale : ℕ} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hH : (M : ℕ) ∣ H) (hMid : (M : ℕ) ∣ mid) (hPos : 0 < H)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (leftOut rightIn : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
    (room : HalfOpenLatticeBox 3)
    (X : FixedOutsideSplitArrayMachine P M movie scale room leftOut rightIn S.time.lo H mid)
    (hRoom : ∀ j, room.lower j ≤ room.upper j) (hRoomPhase : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts →
    Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P W.runChannels +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  intro base slabL slabR left right hLeft hRight
  have hWidth : 0 < H + mid + H := by omega
  have hPeriod : (M : ℕ) ∣ H + mid + H := dvd_add (dvd_add hH hMid) hH
  have hLeftPeriod := (S.outside_phase_data hBottom hPeriod).1
  have hm := fun R hR => hM R hR movie
  have hMachine := X.parts.positive hm hH hMid
  have hJoinLeft := X.input_join.join_charge_across_periodic_wait (wait := 0) (A.lower movie)
    hm hLeftPeriod (dvd_zero _) (fun p hp => (left.outputFits p hp).1)
  rw [Nat.add_zero, S.leftHeight_end] at hJoinLeft
  have hJoinRight := X.output_join.join_charge_across_periodic_wait (wait := 0) S.time.lo
    hm hPeriod (dvd_zero _) (fun p hp => (hMachine.outputFits p hp).1)
  rw [Nat.add_zero] at hJoinRight
  have hRawRoom := periodicMachineRoom_charge_zero hP M hM movie room S.time.lo (H + mid + H)
    hRoom hRoomPhase hPeriod
  exact W.sourceCharge_zero_of_outside_and_machine hm hPeriod hWidth hZero leftOut rightIn X.input X.output leftPorts rightPorts
    (X.forward ∪ X.backward) room.finsetCells S.time.lo (H + mid + H)
    left right hLeft hRight hMachine hRawRoom hJoinLeft hJoinRight

end ContinuousRectangleTilings.ScheduledMovieRealization

end

/-! The four actual source inventories are disjoint, so the scalar
balance is the charge of their literal union. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem runChannels_subset_wrapped : W.runChannels ⊆ W.wrappedPhysical := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨p.val, p.property.1, (W.physicalBox_eq_run p).symm ▸
    (W.packet p).footprint (Finset.mem_union_right _ hu)⟩







end ContinuousRectangleTilings.ScheduledMovieRealization

/-! Run ports already reserved inside a wrapped physical hole contribute
their charge exactly once when the actual parked exterior is balanced. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top H middle gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H) gap countBound
    maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)

theorem splitMachine_ownedOutside_clips_charge_zero_p2mProof_3bf67d4cde6f {scale : ℕ} (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hBottom : (M : ℕ) ∣ bottom)
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hPos : 0 < H)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (L R : ArrayBoundary P movie scale) (room : HalfOpenLatticeBox 3)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (hOrder : ∀ j, room.lower j ≤ room.upper j)
    (hRoom : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j)
    (streams : Finset (Site 4)) (hOwner : streams ∩ W.wrappedPhysical = W.runChannels) :
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streams) ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streams) ∩ slabR) S.outsideStart S.rightHeight →
    finiteRegionCharge P (streams ∩ slabL) + finiteRegionCharge P (streams ∩ slabR) +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  intro base slabL slabR hLeft hRight
  let Q := finiteRegionCharge P
  let U := W.wrappedPhysical
  let portsL := (streams ∩ slabL) \ U
  let portsR := (streams ∩ slabR) \ U
  have hReserve (slab : Finset (Site 4)) :
      (U ∪ streams) ∩ slab = (U ∩ slab) ∪ ((streams ∩ slab) \ U) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hDis (slab : Finset (Site 4)) : Disjoint (U ∩ slab) ((streams ∩ slab) \ U) := by
    apply Finset.disjoint_left.mpr
    intro u hU hSource
    exact (Finset.mem_sdiff.mp hSource).2 (Finset.mem_inter.mp hU).1
  rw [hReserve slabL] at hLeft
  rw [hReserve slabR] at hRight
  have hBalance := W.splitMachine_all_source_charge_zero hP hM hBottom hH hMiddle hPos hZero
    L R portsL portsR room X hOrder hRoom hLeft hRight (hDis slabL) (hDis slabR)
  have hRunOutside : W.runChannels ⊆ slabL ∪ slabR := by
    intro u hu
    exact W.reserveDifference_subset_outside (Finset.mem_sdiff.mpr
      ⟨W.runChannels_subset_wrapped hu,
        fun hv => Finset.disjoint_left.mp W.runChannels_disjoint_rawPhysical hv hu⟩)
  have hSlabs : Disjoint slabL slabR := by
    apply Finset.disjoint_left.mpr
    intro u hL hR
    have hBefore := ((mem_extrudedRegion movie (A.lower movie) S.leftHeight base u).mp hL).2.1
    have hAfter := ((mem_extrudedRegion movie S.outsideStart S.rightHeight base u).mp hR).1
    rw [S.leftHeight_end] at hBefore
    unfold ScheduledDirectionalMovie.outsideStart at hAfter
    omega
  have hRunSplit : (streams ∩ slabL ∩ U) ∪ (streams ∩ slabR ∩ U) = W.runChannels := by
    ext u
    constructor
    · rintro h
      rw [← hOwner]
      rcases Finset.mem_union.mp h with hL | hR
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hL).1).1,
          (Finset.mem_inter.mp hL).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hR).1).1,
          (Finset.mem_inter.mp hR).2⟩
    · intro hu
      have hBoth := hOwner.symm ▸ hu
      obtain ⟨hStream, hWrap⟩ := Finset.mem_inter.mp hBoth
      rcases Finset.mem_union.mp (hRunOutside hu) with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hStream, hl⟩, hWrap⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hStream, hr⟩, hWrap⟩)
  have hSplit (Z : Finset (Site 4)) : Q Z = Q (Z \ U) + Q (Z ∩ U) := by
    have hd : Disjoint (Z \ U) (Z ∩ U) := by
      apply Finset.disjoint_left.mpr
      intro u h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have he : (Z \ U) ∪ (Z ∩ U) = Z := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    rw [← finiteRegionCharge_union _ _ _ hd, he]
  have hSum := finiteRegionCharge_union P (streams ∩ slabL ∩ U) (streams ∩ slabR ∩ U)
    (hSlabs.mono (Finset.inter_subset_left.trans Finset.inter_subset_right)
      (Finset.inter_subset_left.trans Finset.inter_subset_right))
  rw [hRunSplit] at hSum
  change Q portsL + Q portsR + Q W.runChannels + Q (X.forward ∪ X.backward) = 0 at hBalance
  change Q W.runChannels = Q (streams ∩ slabL ∩ U) + Q (streams ∩ slabR ∩ U) at hSum
  change Q (streams ∩ slabL) + Q (streams ∩ slabR) + Q (X.forward ∪ X.backward) = 0
  rw [hSum] at hBalance
  rw [hSplit (streams ∩ slabL), hSplit (streams ∩ slabR)]
  linear_combination (norm := abel) hBalance

end ContinuousRectangleTilings.ScheduledMovieRealization

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.splitMachine_ownedOutside_clips_charge_zero_p2mProof_3bf67d4cde6f := @ContinuousRectangleTilings.ScheduledMovieRealization.splitMachine_ownedOutside_clips_charge_zero_p2mProof_3bf67d4cde6f
