-- Prove2me | Definitions.hex_e8.hex_6c.Def_RectangleTilingsPositiveOrdinaryBankRegistry
-- name    : RectangleTilingsPositiveOrdinaryBankRegistry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:18:57.523105+00:00
-- url     : https://prove2.me/theorems/e86c3129-9cff-5821-a676-74f9a09adb8a
-- title:
--   RectangleTilingsPositiveOrdinaryBankRegistry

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
import Definitions.hex_87.hex_51.Def_RectangleTilingsOrdinaryRecodingRegistry
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_4f.hex_9d.Def_RectangleTilingsOrdinaryRegistryBankClearance
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_79.hex_96.Def_RectangleTilingsOrdinaryBankRecodingPlan
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_24.hex_ec.Def_RectangleTilingsOrdinarySourcePartition
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_e0.hex_cc.Def_RectangleTilingsScheduledRunOwnerUniqueness
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Invoke the stationary-aware unary collar on the active native, array,
and previously parked footprints of an ordinary event. -/
set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open LiteralMoviePorts
open scoped Classical

structure OrdinaryRecodingActiveGeometry {ι : Type} {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : HalfOpenLatticeBox 3) (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (store : ArrayBoundary P movie scale) (minimumPhysical physicalBound nativeGuard : ℕ) : Prop where
  nativeNest : ∀ i ∈ nativeKeys, (native i).IsNestedIn A
  nativeWidth : ∀ i ∈ nativeKeys, ∀ j,
    (minimumPhysical : ℤ) ≤ (native i).upper j - (native i).lower j ∧
      (native i).upper j - (native i).lower j ≤ (physicalBound : ℤ)
  nativeWalls : ∀ i ∈ nativeKeys, ∀ j,
    ((native i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (native i).lower j - A.lower j) ∧
      ((native i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (native i).upper j)
  nativePair : (nativeKeys : Set ι).Pairwise fun p q => (native p).SeparatedBy (native q) (nativeGuard : ℤ)
  heldNest : ∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) scale).IsNestedIn A
  heldWidth : ∀ p ∈ store.carriers, ∀ j,
    (minimumPhysical : ℤ) ≤ (arrayFootprint movie (store.atom p) scale).upper j -
      (arrayFootprint movie (store.atom p) scale).lower j ∧
      (arrayFootprint movie (store.atom p) scale).upper j - (arrayFootprint movie (store.atom p) scale).lower j ≤
        (physicalBound : ℤ)
  heldWalls : ∀ p ∈ store.carriers, ∀ j,
    A.lower j + (nativeGuard : ℤ) ≤ (arrayFootprint movie (store.atom p) scale).lower j ∧
      (arrayFootprint movie (store.atom p) scale).upper j + (nativeGuard : ℤ) ≤ A.upper j
  heldPair : (store.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (store.atom p) scale).SeparatedBy (arrayFootprint movie (store.atom q) scale) (nativeGuard : ℤ)
  cross : ∀ i ∈ nativeKeys, ∀ p ∈ store.carriers,
    (native i).SeparatedBy (arrayFootprint movie (store.atom p) scale) (nativeGuard : ℤ)

namespace LiteralMoviePorts.OrientedUnaryParkingPlan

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



end LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings.ProjectedArray


