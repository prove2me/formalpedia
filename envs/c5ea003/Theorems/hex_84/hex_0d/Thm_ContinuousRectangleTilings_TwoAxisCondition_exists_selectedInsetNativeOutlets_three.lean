-- Prove2me | Theorems.hex_84.hex_0d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_selectedInsetNativeOutlets_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_selectedInsetNativeOutlets_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:25:29.455283+00:00
-- url     : https://prove2.me/theorems/840dd65d-0e3a-5f3f-9940-dcb63d969292
-- title:
--   Inset native outlet in any selected enclosure
-- statement:
--   A chosen private native placement and enclosing transverse box supply an exterior receiver at the specified inset corner, normal side and output height. Its frame lies inside the exact inset window, and its positive tiling and charge statement use the original physical native hole.
-- source:
--   Lean project Theorems/RectangleTilingsSelectedInsetNativeOutlets.lean, lines 16–130. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_40.hex_2a.Def_RectangleTilingsBilateralCapNodes
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_99.hex_ba.Def_RectangleTilingsBoundaryReceiverTemplates
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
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
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_39.hex_0a.Def_RectangleTilingsInsetNativeCornerWindows
import Definitions.hex_07.hex_61.Def_RectangleTilingsPhysicalWindowOutlet
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Produce actual native packets in the inset lateral base of the later
collector, while keeping the full first native box and original hole. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_selectedInsetNativeOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight receiverPad : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      let outerSide := side + 2 * receiverPad
      ∀ (mesh : ℕ+), fat ≤ (mesh : ℕ) → clear ≤ (mesh : ℕ) → depth ≤ (mesh : ℕ) →
      ∀ {κ ι : Type} [Fintype κ] {ambient : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
        (_G : RawWholeFingerGeometry mesh oldBound capDepth ambient physical room lo hi phase normalPeriod)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount escapeGap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
          N rodCount mesh (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap margin length q y level spineY),
      (mesh : ℕ) ≤ escapeGap → (mesh : ℕ) ≤ margin →
      (∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2) →
      (∀ i j, (minimum : ℤ) ≤ (physical i).upper j - (physical i).lower j ∧
        (physical i).upper j - (physical i).lower j ≤ (oldBound : ℤ)) →
      ∀ (E : κ → HalfOpenLatticeBox 2) (corner : κ → Fin 2 → Bool),
      (∀ i, (hull mesh (nativeRoomBase room i) (q i) (y i)).IsNestedIn (E i) ∧
        (E i).IsNestedIn (RodPrivateColumns.transverse ambient)) →
      (∀ i j, (E i).lower j < q i j ∧ q i j + (mesh : ℤ) < (E i).upper j) →
      (∀ i, (E i).lower 1 ≤ y i ∧ y i + (mesh : ℤ) ≤ (E i).upper 1) →
      (∀ i j, (nativeRoomBase room i).upper j - (nativeRoomBase room i).lower j +
        2 * ((PrivateColumnPlacement.lookupWidth N (N + rodCount) mesh
          (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap : ℤ) + margin +
          SparseDetours.reach N mesh mesh mesh escapeGap) < (E i).upper j - (E i).lower j) →
      (∀ i j, (E i).lower j = (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j ∨
        (fat : ℤ) ≤ (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j - (E i).lower j) →
      (∀ i j, (E i).upper j = (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j ∨
        (fat : ℤ) ≤ (E i).upper j - (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j) →
      (∀ i j, (outerSide : ℤ) ≤ (E i).upper j - (E i).lower j) →
      (∀ i j, if corner i j then (E i).lower j + (outerSide : ℤ) ≤ (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j
        else (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j + (outerSide : ℤ) ≤ (E i).upper j) →
      ∀ (i : κ) (reflected : Bool),
      ∃ X : ExteriorReceiver P M a K gap (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)),
        X.source = nativeCapInsetCornerWindow (nativeRoomStart room i) (nativeRoomHeight room i) depth side receiverPad reflected (corner i) (E i) ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapInsetCornerAnchor (E i) side receiverPad (corner i) j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapInsetCornerAnchor (E i) side receiverPad (corner i) j + (side : ℤ)) ∧
        FiniteRegionTiling P (((tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).finsetCells \
          (physical i).finsetCells) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          ((tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).finsetCells \ (physical i).finsetCells) := by sorry
