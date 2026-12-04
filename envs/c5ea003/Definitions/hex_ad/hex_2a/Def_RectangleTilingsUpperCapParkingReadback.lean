-- Prove2me | Definitions.hex_ad.hex_2a.Def_RectangleTilingsUpperCapParkingReadback
-- name    : RectangleTilingsUpperCapParkingReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:26.766648+00:00
-- url     : https://prove2.me/theorems/ad2a2f87-365d-5c8b-b3bf-b35e4f9465d5
-- title:
--   RectangleTilingsUpperCapParkingReadback

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a9.hex_d7.Def_RectangleTilingsActualFinalOutsidePhysical
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_47.hex_e8.Def_RectangleTilingsRealizedMovieRestoration
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_2c.hex_8c.Def_RectangleTilingsActualScheduledParkingConnectors
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The oriented upper-cap clips retain the actual wall, port, and old-array geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

/-- The reflected clips are the original cap outlets. Their normal sides may
touch one ambient wall, with the literal cap's guaranteed depth at that wall. -/
theorem oriented_parking_geometry (minimum minimumPort rawBound clearance parkingPad separation : ℕ)
    (hMinimum : minimum ≤ aperture) (hMinimumPort : minimumPort ≤ aperture)
    (hBound : aperture + (M : ℕ) ≤ rawBound) (hPad : minimum ≤ pad)
    (hContact : parkingPad + (M : ℕ) ≤ pad) (hClear : clearance ≤ pad)
    (hClearGuard : (clearance : ℤ) ≤ guard) (hSep : (separation : ℤ) ≤ guard)
    (hPositive : 0 < pad) :
    let base := projectedLatticeBox A movie
    let source := Z.ports.orientedParkingClip
    (∀ p, (source p).footprint.IsNestedIn base) ∧
    (∀ p j, (minimum : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) ∧
    (∀ p, let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
      ((parkingPad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) ∧
    (∀ p j, j ≠ (source p).normal →
      (minimumPort : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (rawBound : ℤ)) ∧
    (∀ p j, j ≠ (source p).normal → base.lower j + (clearance : ℤ) ≤ (source p).footprint.lower j ∧
      (source p).footprint.upper j + (clearance : ℤ) ≤ base.upper j) ∧
    (∀ p, let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (clearance : ℤ) ≤ (source p).footprint.lower j - base.lower j) ∧
      ((source p).footprint.upper j = base.upper j ∨ (clearance : ℤ) ≤ base.upper j - (source p).footprint.upper j)) ∧
    (∀ p, let j := (source p).normal
      base.lower j < (source p).footprint.lower j ∨ (source p).footprint.upper j < base.upper j) ∧
    Pairwise (fun p q => (source p).footprint.SeparatedBy (source q).footprint (separation : ℤ)) := by
  intro base source
  have hN (p : Fin Z.ports.count) : movie.succAbove (source p).normal = Z.ports.normal p :=
    Z.ports.clipNormal_eq p
  have hInsideWalls (p : Fin Z.ports.count) :
      let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (pad : ℤ) ≤ (source p).footprint.lower j - base.lower j) ∧
      ((source p).footprint.upper j = base.upper j ∨ (pad : ℤ) ≤ base.upper j - (source p).footprint.upper j) :=
    Z.normal_wall p (source p).normal (hN p)
  have hFar (p : Fin Z.ports.count) : let j := (source p).normal
      (pad : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      ((pad : ℤ) ≤ (source p).footprint.lower j - base.lower j ∨ (pad : ℤ) ≤ base.upper j - (source p).footprint.upper j) :=
    Z.normal_far p (source p).normal (hN p)
  have hTrans (p : Fin Z.ports.count) (j : Fin 3) (hj : j ≠ (source p).normal) :
      base.lower j + (clearance : ℤ) ≤ (source p).footprint.lower j ∧
      (source p).footprint.upper j + (clearance : ℤ) ≤ base.upper j := by
    have hn : movie.succAbove j ≠ Z.ports.normal p := fun he =>
      hj (Fin.succAbove_right_injective (he.trans (hN p).symm))
    have ⟨hl, hu⟩ := Z.transverse_guard p j hn
    change base.lower j + guard ≤ (source p).footprint.lower j at hl
    change (source p).footprint.upper j + guard ≤ base.upper j at hu
    exact ⟨by omega, by omega⟩
  have hNest (p : Fin Z.ports.count) : (source p).footprint.IsNestedIn base := by
    intro j
    by_cases hj : j = (source p).normal
    · subst j
      obtain ⟨hl, hu⟩ := hInsideWalls p
      have hWidth := (hFar p).1
      have hPad' := Int.natCast_nonneg pad
      refine ⟨?_, by omega, ?_⟩
      · rcases hl with hl | hl <;> omega
      · rcases hu with hu | hu <;> omega
    · obtain ⟨hl, hu⟩ := hTrans p j hj
      have hClear' := Int.natCast_nonneg clearance
      exact ⟨by omega, (source p).ordered j, by omega⟩
  refine ⟨hNest, ?_, ?_, ?_, hTrans, ?_, ?_, ?_⟩
  · intro p j
    by_cases hj : j = (source p).normal
    · subst j
      exact (Int.ofNat_le.mpr hPad).trans (hFar p).1
    · exact (Int.ofNat_le.mpr hMinimum).trans
        (Z.ports.orientedParkingClip_short_lower aperture Z.port_width p j hj)
  · intro p
    dsimp only
    intro _
    exact (Int.ofNat_le.mpr hContact).trans (hFar p).1
  · intro p j hj
    exact ⟨(Int.ofNat_le.mpr hMinimumPort).trans
      (Z.ports.orientedParkingClip_short_lower aperture Z.port_width p j hj),
      (Z.ports.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hBound)⟩
  · intro p
    exact ⟨(hInsideWalls p).1.imp_right ((Int.ofNat_le.mpr hClear).trans ·),
      (hInsideWalls p).2.imp_right ((Int.ofNat_le.mpr hClear).trans ·)⟩
  · intro p
    have hp := Int.ofNat_lt.mpr hPositive
    exact (hFar p).2.imp (fun h => by omega) (fun h => by omega)
  · intro p q hpq
    exact (Z.port_pair hpq).lower_gap hSep



end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput


