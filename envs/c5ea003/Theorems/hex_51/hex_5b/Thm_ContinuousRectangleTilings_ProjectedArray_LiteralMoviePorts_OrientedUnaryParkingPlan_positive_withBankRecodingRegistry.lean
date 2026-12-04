-- Prove2me | Theorems.hex_51.hex_5b.Thm_ContinuousRectangleTilings_ProjectedArray_LiteralMoviePorts_OrientedUnaryParkingPlan_positive_withBankRecodingRegistry
-- name    : ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan.positive_withBankRecodingRegistry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:19:42.821611+00:00
-- url     : https://prove2.me/theorems/515ba3d1-f0a8-56fd-a867-81241fa84d62
-- title:
--   Positive ordinary parking with the real bank registry
-- statement:
--   An oriented unary parking plan with its actual native boxes, held arrays and fixed bank clips gives a positive recoding stage when the projected complement is neutral. The held boundary stays the same, and the exact physical, prior parked and moving bridge regions are omitted.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveOrdinaryBankRegistry.lean, lines 63–163. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_e8.hex_6c.Def_RectangleTilingsPositiveOrdinaryBankRegistry
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Invoke the stationary-aware unary collar on the active native, array,
and previously parked footprints of an ordinary event. -/
set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

open LiteralMoviePorts
open scoped Classical



section
namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
open ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

variable {τ κ ι σ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {B : HalfOpenLatticeBox 3} {keys : Finset τ}
  {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase B keys J O side gap margin)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {minWidth slotNeed scale : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T B J O W W.upper gap margin minWidth slotNeed)
  (key : Fin T.count → τ) (hKey : ∀ p, key p ∈ keys)
  (hDest : ∀ p, (Q.parking.parked p).footprint.IsNestedIn (L.box (key p, (T.orientedParkingClip p).normal)))
  (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
  (held : ArrayBoundary P movie scale) (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie)
  (before : σ → τ)
  (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (native q).IsNestedIn (O j))
  (hHeld : ∀ q ∈ held.carriers, ∃ j ∈ J, (arrayFootprint movie (held.atom q) scale).IsNestedIn (O j))
  (hFixed : ∀ q ∈ fixed, before q ∈ keys ∧
    (clip q).footprint.IsNestedIn (L.box (before q, (clip q).normal)))
  (hCausal : ∀ p q, q ∈ fixed → before q ≠ key p)

include L key hKey hDest before hNative hHeld hFixed hCausal in
 theorem ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan.positive_withBankRecodingRegistry
    {minimumPort minimumPhysical rodMinimum rawBound pad clearance separation physicalBound nativeCount sourceCount
      nativeGuard sourceGap room : ℕ}
    (fill : ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical rodMinimum rawBound
      minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room)
    (residue : Site 3) (hMargin : clearance ≤ margin) (hGap : sourceGap ≤ gap)
    (hCount : T.count + fixed.card ≤ sourceCount) (hNativeCount : nativeKeys.card + held.carriers.card ≤ nativeCount)
    (hRod : ∀ p, StationaryUnaryRod B (T.orientedParkingClip p) rodMinimum rawBound clearance)
    (hContact : ∀ p, let X := T.orientedParkingClip p
      (X.footprint.lower X.normal = B.lower X.normal ∨ X.footprint.upper X.normal = B.upper X.normal) →
        ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal)
    (hWidth : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (minimumPort : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hSourcePair : Pairwise fun p q => (T.orientedParkingClip p).footprint.SeparatedBy
      (T.orientedParkingClip q).footprint (separation : ℤ))
    (hSourceNative : ∀ p q, q ∈ nativeKeys →
      (T.orientedParkingClip p).footprint.SeparatedBy (native q) (sourceGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ held.carriers →
      (T.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ))
    (hSourceFixed : ∀ p q, q ∈ fixed →
      (T.orientedParkingClip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedRod : ∀ q ∈ fixed, StationaryUnaryRod B (clip q) rodMinimum rawBound clearance)
    (hFixedContact : ∀ q ∈ fixed, let X := clip q
      (X.footprint.lower X.normal = B.lower X.normal ∨ X.footprint.upper X.normal = B.upper X.normal) →
        ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal)
    (hFixedPair : (fixed : Set σ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedNative : ∀ p ∈ fixed, ∀ q ∈ nativeKeys, (clip p).footprint.SeparatedBy (native q) (sourceGap : ℤ))
    (hFixedHeld : ∀ p ∈ fixed, ∀ q ∈ held.carriers,
      (clip p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ))
    (hHeight : (M : ℕ) ≤ Q.chronology.height) (hHeldHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hRoom : ∀ j, (room : ℤ) ≤ B.upper j - B.lower j)
    (activeGeom : OrdinaryRecodingActiveGeometry B nativeKeys native held minimumPhysical physicalBound nativeGuard) :
    let physical := nativeKeys.biUnion (fun q => (native q).finsetCells)
    let prior := fixed.biUnion (fun q => (clip q).footprint.finsetCells)
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ ((physical ∪ prior) ∪ held.footprintSupport)) = 0 →
      PositiveArrayStage B.finsetCells held held
        (extrudedRegion movie W.lower Q.chronology.height (physical ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper))
        W.lower Q.chronology.height := by sorry
