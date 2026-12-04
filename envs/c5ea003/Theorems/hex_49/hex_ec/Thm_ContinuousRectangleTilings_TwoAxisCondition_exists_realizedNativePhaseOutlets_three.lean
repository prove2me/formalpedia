-- Prove2me | Theorems.hex_49.hex_ec.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_realizedNativePhaseOutlets_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_realizedNativePhaseOutlets_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:51:51.414181+00:00
-- url     : https://prove2.me/theorems/49ec8b6d-4b54-51c0-9098-2c5926647c89
-- title:
--   Realized outlets for native phase enclosures
-- statement:
--   From actual whole-finger rooms and a selected private-column placement, construct one native enclosure and a positive exterior receiver per native hole. Each enclosure keeps the room's normal cuts and has controlled lateral growth, while each frame lies in its selected lateral window.
-- source:
--   Lean project Theorems/RectangleTilingsRealizedNativePhaseOutlets.lean, lines 16–181. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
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
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_40.hex_2a.Def_RectangleTilingsBilateralCapNodes
import Definitions.hex_99.hex_ba.Def_RectangleTilingsBoundaryReceiverTemplates
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_39.hex_0a.Def_RectangleTilingsInsetNativeCornerWindows
import Definitions.hex_07.hex_61.Def_RectangleTilingsPhysicalWindowOutlet
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose and tile the full native regions, keeping their original
physical holes and their actual inward packet faces. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_realizedNativePhaseOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ bound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ packetGap outputHeight receiverPad : ℕ, clear ≤ packetGap → a * M + packetGap ≤ outputHeight →
      let depth := a * M + packetGap
      let side := 2 * depth + 2 * packetGap + K * (a * M + M + packetGap)
      let outerSide := side + 2 * receiverPad
      ∀ (firstMesh : ℕ+), fat ≤ (firstMesh : ℕ) → clear ≤ (firstMesh : ℕ) → depth ≤ (firstMesh : ℕ) →
      ∀ {κ ι : Type} [Fintype κ] {A : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {capDepth period : ℕ} {lo hi phase : ℤ}
        (G : RawWholeFingerGeometry firstMesh bound capDepth A physical room lo hi phase period)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse A) lo hi phase
          N rodCount firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin length q y level spineY),
      (firstMesh : ℕ) ≤ gap → (firstMesh : ℕ) ≤ margin → (∀ i, y i + 2 * (firstMesh : ℤ) ≤ A.upper 2) →
      (∀ i j, (minimum : ℤ) ≤ (physical i).upper j - (physical i).lower j ∧
        (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) →
      ∀ (B : HalfOpenLatticeBox 2) (lateralPhase : Site 3) (fine pad rim : ℕ) (reflected : κ → Bool),
      0 < fine → fine ≤ pad → 2 * fine ≤ rim → outerSide ≤ pad → fat ≤ pad →
      (∀ j, B.lower j - A.lower j.succ ≤ (receiverPad : ℤ) ∧ A.upper j.succ - B.upper j ≤ (receiverPad : ℤ)) →
      let H := wholeNativeEnclosure firstMesh room q y
      let expansion := 3 * (wholeFingerExpansion firstMesh capDepth : ℤ) +
        RodTerminalEscapes.radius N rodCount firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin
      let total := expansion + ((pad + fine : ℕ) : ℤ)
      let D₁ : ℤ := (PrivateColumnPlacement.lookupWidth N (N + rodCount) firstMesh
        (wholeFingerWidth bound firstMesh capDepth) firstMesh gap : ℤ) + margin
      let D₂ : ℤ := reach N firstMesh firstMesh firstMesh gap
      2 * (D₁ + D₂) < (pad : ℤ) →
      (∀ j ≠ (0 : Fin 3), (bound : ℤ) + 2 * expansion < A.upper j - A.lower j) →
      (∀ i j, j ≠ (0 : Fin 3) →
        ((physical i).lower j = A.lower j ∨ total + (rim : ℤ) ≤ (physical i).lower j - A.lower j) ∧
        ((physical i).upper j = A.upper j ∨ total + (rim : ℤ) ≤ A.upper j - (physical i).upper j)) →
      ∃ (E : κ → HalfOpenLatticeBox 3) (window : κ → HalfOpenLatticeBox 2)
        (X : ∀ i, ExteriorReceiver P M a K packetGap (E i)),
        (∀ i, (physical i).IsNestedIn (E i) ∧ (E i).IsNestedIn A) ∧
        (∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) ∧
        (∀ i j, (physical i).lower j - (E i).lower j ≤ total ∧ (E i).upper j - (physical i).upper j ≤ total) ∧
        (∀ i (j : Fin 2), (outerSide : ℤ) ≤ (E i).upper j.succ - (E i).lower j.succ) ∧
        (∀ i (j : Fin 2), let k := j.succ
          ((E i).lower k = A.lower k ∨ (rim : ℤ) ≤ (E i).lower k - A.lower k) ∧
          ((E i).upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - (E i).upper k) ∧
          (E i).lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) fine ∧
          (E i).upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) fine) ∧
        (∀ i, (window i).IsNestedIn B ∧ (window i).IsNestedIn (tailLatticeBox (E i)) ∧
          (∀ j, (window i).upper j - (window i).lower j = (side : ℤ)) ∧
          (∀ j : Fin 2, (window i).lower j ≤ (X i).frame.frame.box.lower j.succ ∧
            (X i).frame.frame.box.upper j.succ ≤ (window i).upper j)) ∧
        (∀ i, (X i).axis = 0 ∧ (X i).reflected = reflected i ∧ (X i).height = outputHeight ∧
          FiniteRegionTiling P (((E i).finsetCells \ (physical i).finsetCells) ∪ (X i).output)) := by sorry
