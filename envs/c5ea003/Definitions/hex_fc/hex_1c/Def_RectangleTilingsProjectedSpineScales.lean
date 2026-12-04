-- Prove2me | Definitions.hex_fc.hex_1c.Def_RectangleTilingsProjectedSpineScales
-- name    : RectangleTilingsProjectedSpineScales
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:28:51.92271+00:00
-- url     : https://prove2.me/theorems/fc1c1d0c-641e-5f58-a8e0-b2a779cc2bda
-- title:
--   RectangleTilingsProjectedSpineScales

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_7b.hex_2c.Def_RectangleTilingsCoarseWholeFingerRooms
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_31.hex_3b.Def_RectangleTilingsCapLeadSliceShapes
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_40.hex_2a.Def_RectangleTilingsBilateralCapNodes
import Definitions.hex_99.hex_ba.Def_RectangleTilingsBoundaryReceiverTemplates
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_39.hex_0a.Def_RectangleTilingsInsetNativeCornerWindows
import Definitions.hex_07.hex_61.Def_RectangleTilingsPhysicalWindowOutlet
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement

/-! Choose the native outlet width and cap short dimensions before the
second collector guard, and reserve the cap bands after that guard. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

private def phaseSpineMultiple (step : ℕ+) (floor : ℕ) : ℕ+ :=
  ⟨(step : ℕ) * (floor + 1), Nat.mul_pos step.pos (Nat.succ_pos _)⟩

private theorem phaseSpineMultiple_ge (step : ℕ+) (floor : ℕ) :
    floor ≤ (phaseSpineMultiple step floor : ℕ) := by
  have h := Nat.mul_le_mul_right (floor + 1) (show 1 ≤ (step : ℕ) from step.pos)
  simpa only [phaseSpineMultiple, one_mul] using (Nat.le_succ floor).trans (by simpa only [one_mul] using h)

private theorem phaseSpineMultiple_dvd (step : ℕ+) (floor : ℕ) :
    (step : ℕ) ∣ (phaseSpineMultiple step floor : ℕ) :=
  dvd_mul_right _ _

structure ProjectedSpineEarlyScales (M fine : ℕ+) (a nativeK capK nativeFat capFat packetGap
    physicalBound rodBound capDepth n k : ℕ) where
  firstMesh : ℕ+
  capHeight : ℕ+
  capWidth : ℕ+
  nativePad : ℕ
  firstPeriod : (M : ℕ) ∣ (firstMesh : ℕ)
  firstFat : nativeFat ≤ (firstMesh : ℕ)
  firstDepth : a * (M : ℕ) + packetGap ≤ (firstMesh : ℕ)
  firstGap : packetGap ≤ (firstMesh : ℕ)
  firstRods : rodBound ≤ wholeFingerWidth physicalBound firstMesh capDepth
  capHeightPeriod : (M : ℕ) ∣ (capHeight : ℕ)
  capHeightFloor : max capFat (a * (M : ℕ) + packetGap) ≤ (capHeight : ℕ)
  capWidthGrid : (fine : ℕ) ∣ (capWidth : ℕ)
  capWidthFloor : max capFat (projectedOutletWindowWidth M a capK packetGap) ≤ (capWidth : ℕ)
  nativePadFine : (fine : ℕ) ≤ nativePad
  nativePadFrame :
    (2 * (a * (M : ℕ) + packetGap) + 2 * packetGap +
      nativeK * (a * (M : ℕ) + (M : ℕ) + packetGap)) + 2 * (2 * (fine : ℕ)) ≤ nativePad
  nativePadFat : nativeFat ≤ nativePad
  nativePadClearance :
    let mesh := (firstMesh : ℕ)
    let width := wholeFingerWidth physicalBound mesh capDepth
    let gap := 3 * mesh + 1
    2 * ((PrivateColumnPlacement.lookupWidth n (n + k) mesh width mesh gap : ℤ) +
      mesh + reach n mesh mesh mesh gap) < (nativePad : ℤ)

def projectedSpineEarlyScales (M fine : ℕ+) (a nativeK capK nativeFat capFat packetGap
    physicalBound rodBound capDepth n k : ℕ) :
    ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k := by
  let depth := a * (M : ℕ) + packetGap
  let side := 2 * depth + 2 * packetGap + nativeK * (a * (M : ℕ) + (M : ℕ) + packetGap)
  let need := nativeFat + depth + packetGap + rodBound
  let first := phaseSpineMultiple M need
  let mw := wholeFingerWidth physicalBound first capDepth
  let gap := 3 * (first : ℕ) + 1
  let tol : ℤ := 2 * ((PrivateColumnPlacement.lookupWidth n (n + k) first mw first gap : ℤ) +
    first + reach n first first first gap)
  let pad := tol.toNat + (fine : ℕ) + side + 2 * (2 * (fine : ℕ)) + nativeFat + 1
  have hFirst : need ≤ (first : ℕ) := phaseSpineMultiple_ge M need
  have hTol : tol ≤ (tol.toNat : ℤ) := by omega
  refine ⟨first, phaseSpineMultiple M (max capFat depth),
    phaseSpineMultiple fine (max capFat (projectedOutletWindowWidth M a capK packetGap)),
    pad, phaseSpineMultiple_dvd M need, ?_, ?_, ?_, ?_,
    phaseSpineMultiple_dvd M _, phaseSpineMultiple_ge M _,
    phaseSpineMultiple_dvd fine _, phaseSpineMultiple_ge fine _, ?_, ?_, ?_, ?_⟩
  · dsimp only [need] at hFirst
    omega
  · dsimp only [need] at hFirst
    exact (by omega : depth ≤ (first : ℕ))
  · dsimp only [need] at hFirst
    omega
  · dsimp only [need] at hFirst
    dsimp only [wholeFingerWidth, wholeFingerExpansion]
    omega
  · dsimp only [pad]
    omega
  · dsimp only [pad, side, depth]
    omega
  · dsimp only [pad]
    omega
  · change tol < (pad : ℤ)
    dsimp only [pad]
    push_cast
    omega

namespace ProjectedSpineEarlyScales

variable {M fine : ℕ+} {a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k : ℕ}

def nativeReach
    (S : ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k) : ℤ :=
  (3 * (wholeFingerExpansion S.firstMesh capDepth : ℤ) +
    RodTerminalEscapes.radius n k S.firstMesh
      (wholeFingerWidth physicalBound S.firstMesh capDepth) S.firstMesh (3 * (S.firstMesh : ℕ) + 1) S.firstMesh) +
    ((S.nativePad + (fine : ℕ) : ℕ) : ℤ)

def outputFrameBound
    (S : ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k) : ℕ :=
  max (2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + nativeK * (a * (M : ℕ) + (M : ℕ) + packetGap))
    S.capWidth

def mixedRodBound
    (S : ProjectedSpineEarlyScales M fine a nativeK capK nativeFat capFat packetGap physicalBound rodBound capDepth n k) : ℕ :=
  rodBound + (physicalBound + 2 * S.nativeReach.toNat) +
    max (S.capHeight : ℕ) (max (S.capWidth : ℕ) (3 * (fine : ℕ)))

end ProjectedSpineEarlyScales

end ContinuousRectangleTilings


