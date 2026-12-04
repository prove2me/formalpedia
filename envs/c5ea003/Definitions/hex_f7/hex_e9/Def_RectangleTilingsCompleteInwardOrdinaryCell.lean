-- Prove2me | Definitions.hex_f7.hex_e9.Def_RectangleTilingsCompleteInwardOrdinaryCell
-- name    : RectangleTilingsCompleteInwardOrdinaryCell
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:21:04.007128+00:00
-- url     : https://prove2.me/theorems/f7e9b963-653b-58dc-88e0-4c24b3fa2ca6
-- title:
--   RectangleTilingsCompleteInwardOrdinaryCell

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
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_b5.hex_fc.Def_RectangleTilingsCapInventoryPhases
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
import Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile either actual local parking branch and update the same
chronological held stock. If an event emits no rods, its real birth and
positive waiting collar still run at the selected clock. -/
set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open OutsideCellBatch LiteralMoviePorts
open scoped Classical

variable {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4} {lo hi : ℤ}
  {C : LiteralMovieChronology lo hi M} {A : HalfOpenLatticeBox 3} {τ κ : Type} {phase : Site 3}
  {keys : Finset τ} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ}
  (L : PreselectedTransverseLanes mesh phase A keys J obs side gap margin)
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U)
  (hCount : T.count ≤ ports) {birth park : EventInterval}
  {physical : Finset (Site 4)} {native prior released : Finset (Site 3)} {scale terminal slotNeed inset : ℕ}
  (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)

structure InwardOrdinaryParkingSelection (born held : ArrayBoundary P movie scale) where
  plan : OrientedUnaryParkingPlan (P := P) T A J obs park park.upper gap margin terminal slotNeed
  key : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ keys
  dest : ∀ p : Fin T.count, (plan.parking.parked p).footprint.IsNestedIn
    (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal))
  inset_proof : ∀ p : Fin T.count, (plan.parking.parked p).BankInset
    (L.box (address (k, p.castLE hCount), (plan.parking.parked p).normal)) inset
  extend : ∀ p, FiniteRegionTiling P (plan.steps.laterBridge hi clock.park_before_finish clock.park_finish_phase p).cells
  avoids : ∀ p, Disjoint (plan.steps.laterBridge hi clock.park_before_finish clock.park_finish_phase p).cells physical
  collar : ∀ store : ArrayBoundary P movie scale,
    store.carriers = held.carriers ∪ born.carriers →
    store.footprintSupport = held.footprintSupport ∪ born.footprintSupport →
    (∀ p ∈ store.carriers, store.height p ≤ (M : ℕ)) →
    finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ ((native ∪ prior) ∪ store.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells store store
      (extrudedRegion movie park.lower plan.chronology.height (native ∪ prior) ∪
        plan.steps.literalBridgeCells.filter (fun u => park.lower ≤ u movie ∧ u movie < park.upper))
      park.lower plan.chronology.height

namespace InwardOrdinaryCellShape



end InwardOrdinaryCellShape
end ContinuousRectangleTilings.ProjectedArray


