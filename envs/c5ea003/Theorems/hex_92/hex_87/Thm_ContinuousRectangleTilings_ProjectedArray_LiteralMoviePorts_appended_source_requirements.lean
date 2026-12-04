-- Prove2me | Theorems.hex_92.hex_87.Thm_ContinuousRectangleTilings_ProjectedArray_LiteralMoviePorts_appended_source_requirements
-- name    : ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.appended_source_requirements
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:51:56.837849+00:00
-- url     : https://prove2.me/theorems/9287960b-98cc-58b7-a583-6279fab5488d
-- title:
--   Exact source requirements for appended ordinary and run ports
-- statement:
--   Appending ordinary and protected run ports yields the source requirements for the next parking stage. The ordinary part lies in the birth slab, while the original bridge cells of the run part that reach into that slab belong to the literal physical mask. The ordinary projected ports and the released run region are disjoint, and their union avoids both native and prior stock.
-- source:
--   Lean project Theorems/RectangleTilingsOrdinaryAppendedSources.lean, lines 23–113. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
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
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_36.hex_7e.Def_RectangleTilingsOutsideCellParkingMask
import Definitions.hex_4b.hex_45.Def_RectangleTilingsExtendLocalParking
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the actual source requirements for one ordinary recoding from
its two literal emitted families. Run-owned sources remain in the
physical wrapper and the exterior sources occur once in the mask. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

theorem ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.appended_source_requirements
    {P : Finset (Box 4)} {κ : Type} {B : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {park : EventInterval} {arrival : ℤ}
    {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) (ordinary.append run hDis) B J obstacle park arrival gap margin minWidth slotNeed)
    (birth : EventInterval) (hCut : birth.upper = park.lower) (physical : Finset (Site 4))
    (native prior released : Finset (Site 3))
    (hExterior : (if forward then U else reflectRegion movie 0 U) ⊆ extrudedRegion movie birth.lower birth.width B.finsetCells)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hReleased : released ⊆ B.finsetCells \ (native ∪ prior))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hStarts : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start) :
    let T := ordinary.append run hDis
    let external := ordinary.compositeLeft run hDis
    (∀ p, birth.lower ≤ (T.orientedParkingClip p).start) ∧
    (∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ B.finsetCells) ∧
    (∀ p ∈ external, (T.orientedParkingClip p).movieCells ⊆ extrudedRegion movie birth.lower birth.width B.finsetCells) ∧
    (∀ p : Fin T.count, p ∉ external →
      (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ∩ extrudedRegion movie birth.lower birth.width B.finsetCells ⊆ physical) ∧
    (∀ p : Fin T.count, p ∉ external → (T.orientedParkingClip p).footprint.finsetCells ⊆ released) ∧
    Disjoint released (external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)) ∧
    released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells) ⊆
      B.finsetCells \ (native ∪ prior) ∧
    external.biUnion (fun p => (T.orientedParkingClip p).movieCells) = if forward then U else reflectRegion movie 0 U := by sorry
