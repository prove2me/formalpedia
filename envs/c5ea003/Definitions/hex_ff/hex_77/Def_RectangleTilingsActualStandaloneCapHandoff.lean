-- Prove2me | Definitions.hex_ff.hex_77.Def_RectangleTilingsActualStandaloneCapHandoff
-- name    : RectangleTilingsActualStandaloneCapHandoff
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:47:59.488039+00:00
-- url     : https://prove2.me/theorems/ff773289-7e96-5171-84ef-e5847b4d8784
-- title:
--   RectangleTilingsActualStandaloneCapHandoff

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_22.hex_62.Def_RectangleTilingsStandaloneCapParkedPrefix
import Definitions.hex_fb.hex_d0.Def_RectangleTilingsTimedNativeBackwardHandoff
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab

/-! After standalone upper parking, the actual native gap advances the
same inward seed and the same parked lanes to the first ordinary cell. -/

set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem finalPhysical_clip_of_subinterval
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hGap : S.finalOutsideCut < A.upper movie - (top : ℤ))
    (lo : ℤ) (height : ℕ) (hLo : S.finalOutsideCut ≤ lo) (hHi : lo + (height : ℤ) ≤ A.upper movie) :
    W.wrappedPhysical ∩ extrudedRegion movie lo height (projectedLatticeBox A movie).finsetCells =
      extrudedRegion movie lo height S.finalPhysicalBase := by
  let base := (projectedLatticeBox A movie).finsetCells
  let hull := extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base
  let slab := extrudedRegion movie lo height base
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  have hBase : S.finalPhysicalBase ⊆ base := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    have h := hNest p (Finset.mem_filter.mp hp).1
    have hn : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => h (movie.succAbove j)
    exact hn.finsetCells_subset
  have hSlab : slab ⊆ hull := by
    intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hLo.trans hl, hEnd.symm ▸ hh.trans_le hHi, hb⟩
  change W.wrappedPhysical ∩ slab = _
  rw [show W.wrappedPhysical ∩ slab = (W.wrappedPhysical ∩ hull) ∩ slab by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hSlab], ← W.finalPhysical_reserve_exact hNest hGap]
  ext u
  simp only [slab, Finset.mem_inter, mem_extrudedRegion, hEnd]
  exact ⟨fun ⟨⟨_, _, hs⟩, hl, hh, _⟩ => ⟨hl, hh, hs⟩,
    fun ⟨hl, hh, hs⟩ => ⟨⟨hLo.trans hl, hh.trans_le hHi, hs⟩, hl, hh, hBase hs⟩⟩

theorem actualStandaloneCap_inwardHandoff
    (Rcap : UpperCapRecodingWindow S) (hFace : Rcap.window.upper = A.upper movie - (top : ℤ))
    (hLeft : S.finalOutsideCut ≤ Rcap.window.lower) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    {α κ : Type} {K : Finset α} {source : α → PeriodicMovieClip M movie}
    {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3} {bankGap bankMargin minWidth : ℕ}
    (F : FixedRunParking M movie (projectedLatticeBox A movie) K source J obs bankGap bankMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M) (hCount : C.count = K.card)
    (D : F.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (Y : ↥K → StraightMovieBridge M movie) (hOut : ∀ p, (Y p).outgoing = (D.Y p).outgoing)
    (hOld : ((Finset.univ.biUnion fun p => (Y p).cells).filter fun u => u movie < -Rcap.window.lower) =
      ((Finset.univ.biUnion fun p => (D.Y p).cells).filter fun u => u movie < -Rcap.window.lower))
    (hSource : ∀ p ∈ K, (source p).footprint.IsNestedIn (projectedLatticeBox A movie))
    (hMin : 0 < minWidth) (hHeight : 0 < C.height)
    (hArrive : ∀ p, -S.outsideStart ≤ (Y p).arrival)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    {scale : ℕ} (held : ArrayBoundary P movie scale) :
    let base := (projectedLatticeBox A movie).finsetCells
    let capWorld := Finset.univ.biUnion fun p => (D.X p).cells ∪ (Y p).cells
    let parked := K.biUnion fun p => (F.parked p).footprint.finsetCells
    let world := reflectRegion movie 0 W.wrappedPhysical ∪ capWorld
    PositiveArrayStage base held held
      (extrudedRegion movie (-Rcap.window.upper) C.height S.finalPhysicalBase ∪
        D.literalBridgeCells.filter (fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower))
      (-Rcap.window.upper) C.height →
    RightEdgeStageSource M base world held (-S.finalOutsideCut) ∧
      (∀ (lo : ℤ) (height : ℕ), -S.finalOutsideCut ≤ lo → lo + (height : ℤ) ≤ -S.outsideStart →
        maskedMovieSlice movie (lo - 1) capWorld base = parked ∧
        capWorld ∩ extrudedRegion movie lo height base = extrudedRegion movie lo height parked) := by
  intro base capWorld parked world hPark
  have hWin : Rcap.window.lower + (C.height : ℤ) = Rcap.window.upper := by
    have h := C.height_cast
    omega
  have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) := by
    have h := Int.natCast_pos.mpr hHeight
    omega
  have hParkPhysical : W.wrappedPhysical ∩ extrudedRegion movie Rcap.window.lower C.height base =
      extrudedRegion movie Rcap.window.lower C.height S.finalPhysicalBase :=
    W.finalPhysical_clip_of_subinterval hNest hGap _ _ hLeft (by rw [hWin, hFace]; have h := Int.natCast_nonneg top; omega)
  obtain ⟨hSeed, hStationary⟩ := D.timedNativeBackward_handoff Y hOut hOld hSource hMin hHeight
    W.wrappedPhysical S.finalPhysicalBase (-S.outsideStart) hArrive held (by simpa only [neg_neg] using hParkPhysical) hPark
  refine ⟨?_, fun lo height hl hh => hStationary lo height ((neg_le_neg hLeft).trans hl) hh⟩
  by_cases hEq : S.finalOutsideCut = Rcap.window.lower
  · simpa only [hEq] using hSeed
  have hStrict : S.finalOutsideCut < Rcap.window.lower := lt_of_le_of_ne hLeft hEq
  let wait := (Rcap.window.lower - S.finalOutsideCut).toNat
  have hWait : (wait : ℤ) = Rcap.window.lower - S.finalOutsideCut :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hLeft)
  have hWaitPos : 0 < wait := by apply Int.natCast_pos.mp; omega
  have hPeriodC : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hPeriodic : (M : ℕ) ∣ wait := by
    have hWidth := S.finalOutsideWidth_cast
    have hn : S.finalOutsideWidth = C.height + wait := by omega
    have hd := Nat.dvd_sub S.finalOutsideWidth_dvd hPeriodC
    rwa [hn, Nat.add_sub_cancel_left] at hd
  have hEnd : -Rcap.window.lower + (wait : ℤ) = -S.finalOutsideCut := by omega
  obtain ⟨hPhase, _, _, hWaitStage⟩ := D.wait_after_actualParking held S.finalPhysicalBase hMin hHeight
    hM (-Rcap.window.lower) wait hWaitPos hPeriodic hPark
  have hNative := W.finalPhysical_clip_of_subinterval hNest hGap S.finalOutsideCut wait le_rfl
    (by have h := Rcap.inside.2; have hN := Int.natCast_nonneg top; omega)
  have hInter (U V : Finset (Site 4)) : reflectRegion movie 0 (U ∩ V) =
      reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hr := congrArg (reflectRegion movie 0) hNative
  have hTime : 0 - (S.finalOutsideCut + (wait : ℤ)) = -Rcap.window.lower := by omega
  rw [hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hTime] at hr
  have hParked := (hStationary (-Rcap.window.lower) wait le_rfl
    (hEnd.symm ▸ neg_le_neg S.collector_le_finalOutsideCut)).2
  have hRegion : world ∩ extrudedRegion movie (-Rcap.window.lower) wait base =
      extrudedRegion movie (-Rcap.window.lower) wait (S.finalPhysicalBase ∪ parked) := by
    change (reflectRegion movie 0 W.wrappedPhysical ∪ capWorld) ∩
      extrudedRegion movie (-Rcap.window.lower) wait base = _
    rw [Finset.union_inter_distrib_right, hr, hParked]
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [← hRegion] at hWaitStage
  exact RightEdgeStageSource.constant (held.periodicRepresentative M) _ wait hWaitPos hEnd hWaitStage
    (ArrayBoundary.phaseMatched_symm hPhase)

end ContinuousRectangleTilings.ScheduledMovieRealization


