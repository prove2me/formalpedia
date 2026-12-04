-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualMovieMachinePlan.choose_with_selectedStages
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:24:03.273079+00:00
-- url     : https://prove2.me/submissions/50ff37bf-d344-4f46-b7dc-0171f9a15c39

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_a6.hex_16.Def_RectangleTilingsUniformRunRecodingBudgets
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Theorems.hex_2e.hex_86.Thm_ContinuousRectangleTilings_exists_uniformUnaryParkingChronology
import Theorems.hex_f7.hex_9b.Thm_ContinuousRectangleTilings_exists_freePeriodicMovieInterval_with_rightSlack
import Theorems.hex_0a.hex_56.Thm_ContinuousRectangleTilings_ProjectedArray_exists_arrayGrid_endpointRooms
import Theorems.hex_dc.hex_7b.Thm_ContinuousRectangleTilings_exists_uniform_preselectedTransverseLanes

/-! A reserved periodic interval outside finitely many bounded event bands. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem exists_freePeriodicMovieInterval {ι : Type*}
    (M : ℕ+) (I : Finset ι) (band : ι → EventInterval)
    (start finish : ℤ) (length bound gap : ℕ) (hLength : (M : ℕ) ∣ length)
    (hBound : ∀ p ∈ I, (band p).width ≤ bound)
    (hWide : ((((I.card + 1) * ((length + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start) :
    ∃ start₀ : ℤ,
      start ≤ start₀ ∧ start₀ + (length : ℤ) ≤ finish ∧
      start₀ ≡ start [ZMOD (M : ℤ)] ∧ start₀ + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      ∀ p ∈ I, start₀ + (length : ℤ) + (gap : ℤ) ≤ (band p).lower ∨
        (band p).upper + (gap : ℤ) ≤ start₀ := by
  obtain ⟨lo, hLo, hHi, hPhaseLo, hPhaseHi, hClear⟩ :=
    exists_freePeriodicMovieInterval_with_rightSlack M I band start finish length bound gap hLength hBound hWide
  exact ⟨lo, hLo, by omega, hPhaseLo, hPhaseHi, hClear⟩

end ContinuousRectangleTilings

end

/-! Choose an actual periodic array room clear of every stationary obstacle. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings

/-- A finite family may have arbitrarily long normal supports. One
short coordinate per obstacle suffices to place a periodic room with
any prescribed width and clearance. -/
theorem exists_periodicRoom_avoiding_shortSides {d : ℕ} {ι : Type*}
    (A : HalfOpenLatticeBox d) (I : Finset ι) (O : ι → HalfOpenLatticeBox d)
    (M : ℕ+) (length : Fin d → ℕ) (bound margin gap : ℕ)
    (hLength : ∀ j, 0 < length j ∧ (M : ℕ) ∣ length j)
    (hOrder : ∀ p ∈ I, ∀ j, (O p).lower j ≤ (O p).upper j)
    (hShort : ∀ p ∈ I, ∃ j, (O p).upper j - (O p).lower j ≤ (bound : ℤ))
    (hWide : ∀ j, ((((I.card + 1) * ((length j + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ)
      + 2 * (margin : ℤ) ≤ A.upper j - A.lower j) :
    ∃ R : HalfOpenLatticeBox d,
      (∀ j, A.lower j + (margin : ℤ) ≤ R.lower j ∧ R.upper j + (margin : ℤ) ≤ A.upper j) ∧
      (∀ j, R.upper j - R.lower j = (length j : ℤ)) ∧
      (∀ j, R.lower j ≡ A.lower j + (margin : ℤ) [ZMOD (M : ℤ)]) ∧
      (∀ p ∈ I, R.SeparatedBy (O p) (gap : ℤ)) := by
  classical
  let keep (j : Fin d) := I.filter (fun p => (O p).upper j - (O p).lower j ≤ (bound : ℤ))
  let bar (j : Fin d) (p : ι) : EventInterval :=
    if hp : p ∈ I then ⟨(O p).lower j, (O p).upper j, hOrder p hp j⟩ else EventInterval.point 0
  have read (j : Fin d) (p : ι) (hp : p ∈ keep j) :
      (bar j p).lower = (O p).lower j ∧ (bar j p).upper = (O p).upper j := by
    have hm := (Finset.mem_filter.mp hp).1
    simp [bar, hm]
  have line (j : Fin d) :=
    exists_freePeriodicMovieInterval M (keep j) (bar j) (A.lower j + (margin : ℤ))
      (A.upper j - (margin : ℤ)) (length j) bound gap
      (hLength j).2
      (fun p hp => by
        apply Int.ofNat_le.mp
        rw [(bar j p).width_cast, (read j p hp).1, (read j p hp).2]
        exact (Finset.mem_filter.mp hp).2)
      (by
        let pitch := (length j + bound + 2 * gap + 1) * (M : ℕ)
        have hCard : (keep j).card ≤ I.card := Finset.card_filter_le _ _
        have hn : ((keep j).card + 1) * pitch ≤ (I.card + 1) * pitch :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ hCard)
        have hN := Int.ofNat_le.mpr hn
        have hW := hWide j
        change (((I.card + 1) * pitch : ℕ) : ℤ) + 2 * (margin : ℤ) ≤ A.upper j - A.lower j at hW
        change ((((keep j).card + 1) * pitch : ℕ) : ℤ) ≤ _ 
        omega)
  choose lo hLo hUp hPhase _ hClear using line
  let R : HalfOpenLatticeBox d := ⟨lo, fun j => lo j + (length j : ℤ)⟩
  refine ⟨R, fun j => ⟨hLo j, by have := hUp j; change lo j + (length j : ℤ) + (margin : ℤ) ≤ _; omega⟩,
    fun j => add_sub_cancel_left _ _, hPhase, ?_⟩
  intro p hp
  obtain ⟨j, hj⟩ := hShort p hp
  have hm : p ∈ keep j := Finset.mem_filter.mpr ⟨hp, hj⟩
  exact ⟨j, by simpa only [(read j p hm).1, (read j p hm).2] using hClear j p hm⟩

end ContinuousRectangleTilings

end

/-! Choose a shared physical array-machine room with all prescribed endpoint cells. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

/-- The geometry is chosen before placing any individual array atom.
Every numbered endpoint cell has an actual periodic room inside both
its assigned row and its assigned column. -/
theorem exists_clearArrayMachineEndpointGrid {ι : Type*}
    (ambient : HalfOpenLatticeBox 3) (I : Finset ι) (O : ι → HalfOpenLatticeBox 3)
    (M : ℕ+) (rows cols width depth side margin outerMargin gap bound n : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hRows : 0 < rows) (hCols : 0 < cols) (hWidth : 0 < width)
    (hDepth : 0 < depth) (hWP : (M : ℕ) ∣ width) (hDP : (M : ℕ) ∣ depth)
    (hSide : 0 < side) (hSP : (M : ℕ) ∣ side)
    (hSize : 2 * margin + side ≤ width)
    (hDepthSize : 2 * margin + side + n * (side + margin) ≤ depth)
    (hOrdered : ∀ p ∈ I, ∀ j, (O p).lower j ≤ (O p).upper j)
    (hShort : ∀ p ∈ I, ∃ j, (O p).upper j - (O p).lower j ≤ (bound : ℤ)) :
    let length : Fin 3 → ℕ := ![rows * width, cols * width, depth]
    (∀ j, ((((I.card + 1) * ((length j + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ)
      + 2 * (outerMargin : ℤ) ≤ ambient.upper j - ambient.lower j) →
    ∃ B : HalfOpenLatticeBox 3, ∃ cell : Fin n → HalfOpenLatticeBox 3,
      B.IsNestedIn ambient ∧
      (∀ j, B.upper j - B.lower j = (length j : ℤ)) ∧
      (∀ j, ambient.lower j + (outerMargin : ℤ) ≤ B.lower j ∧
        B.upper j + (outerMargin : ℤ) ≤ ambient.upper j) ∧
      (∀ p ∈ I, B.SeparatedBy (O p) (gap : ℤ)) ∧
      (∀ p j, (cell p).upper j - (cell p).lower j = (side : ℤ)) ∧
      (∀ p, (cell p).IsNestedIn B) ∧
      (∀ p j (S : HalfOpenLatticeBox 3), (S = arrayGridStrip B 0 width (row p).val ∨
        S = arrayGridStrip B 1 width (col p).val) →
        S.lower j + (margin : ℤ) ≤ (cell p).lower j ∧ (cell p).upper j + (margin : ℤ) ≤ S.upper j) ∧
      Pairwise (fun p q => (cell p).SeparatedBy (cell q) (margin : ℤ)) := by
  intro length hAvailable
  have hLength (j : Fin 3) : 0 < length j ∧ (M : ℕ) ∣ length j := by
    fin_cases j
    · exact ⟨Nat.mul_pos hRows hWidth, hWP.trans (dvd_mul_left _ _)⟩
    · exact ⟨Nat.mul_pos hCols hWidth, hWP.trans (dvd_mul_left _ _)⟩
    · exact ⟨hDepth, hDP⟩
  obtain ⟨B, hMargin, hDims, _, hClear⟩ := exists_periodicRoom_avoiding_shortSides ambient I O M length
    bound outerMargin gap hLength hOrdered hShort hAvailable
  have hN (j : Fin 3) : ambient.lower j ≤ B.lower j ∧ B.lower j ≤ B.upper j ∧ B.upper j ≤ ambient.upper j := by
    have hm := hMargin j
    have hw := hDims j
    have hn : (0 : ℤ) ≤ length j := Int.natCast_nonneg _
    have hO : (0 : ℤ) ≤ outerMargin := Int.natCast_nonneg _
    exact ⟨by omega, by omega, by omega⟩
  have hBDepth : ((2 * margin + side + n * (side + margin) : ℕ) : ℤ) ≤ B.upper 2 - B.lower 2 :=
    (Int.ofNat_le.mpr hDepthSize).trans (hDims 2).symm.le
  have hBRows : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0 := by
    simpa only [Nat.cast_mul] using (hDims 0).symm.le
  have hBCols : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1 := by
    simpa only [Nat.cast_mul] using (hDims 1).symm.le
  obtain ⟨cell, hSide', _, hSlots, hSep⟩ :=
    exists_arrayGrid_endpointRooms B M width side margin n rows cols row col hSize hBDepth hBRows hBCols hSide hSP
  refine ⟨B, cell, hN, hDims, hMargin, hClear, hSide', ?_, hSlots, hSep⟩
  intro p j
  have h := hSlots p j (arrayGridStrip B 0 width (row p).val) (Or.inl rfl)
  have hs := hSide' p j
  have hN' := hN j
  have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
  by_cases he : j = 0
  · subst j
    simp only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_self] at h
    have hLeft : (0 : ℤ) ≤ ((row p).val : ℤ) * (width : ℤ) := by positivity
    have hP : ((row p).val + 1 : ℕ) ≤ rows := (row p).isLt
    have hRight := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hP : (((row p).val + 1 : ℕ) : ℤ) ≤ rows)
      (Int.natCast_nonneg width)
    push_cast at hRight
    exact ⟨by omega, by omega, by omega⟩
  · simp only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] at h
    exact ⟨by omega, by omega, by omega⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! Prescribe an endpoint cell for every possible event residue. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray





/-- Periodic machine dimensions can be selected from geometry budgets
before any of the actual array carrier keys have been placed. -/
theorem exists_arrayMachine_periodicDimensions (M : ℕ+) (n sideFloor widthFloor margin : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧
      (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      sideFloor ≤ side ∧ widthFloor ≤ width ∧ widthFloor ≤ depth ∧
      2 * margin + side ≤ width ∧ 2 * margin + side + n * (side + margin) ≤ depth := by
  let side := (sideFloor + 1) * (M : ℕ)
  let width := (max widthFloor (2 * margin + side) + 1) * (M : ℕ)
  let depth := (max widthFloor (2 * margin + side + n * (side + margin)) + 1) * (M : ℕ)
  have hS : sideFloor + 1 ≤ side := by
    simpa [side] using Nat.mul_le_mul_left (sideFloor + 1) M.pos
  have hW : max widthFloor (2 * margin + side) + 1 ≤ width := by
    simpa [width] using Nat.mul_le_mul_left (max widthFloor (2 * margin + side) + 1) M.pos
  have hD : max widthFloor (2 * margin + side + n * (side + margin)) + 1 ≤ depth := by
    simpa [depth] using Nat.mul_le_mul_left (max widthFloor (2 * margin + side + n * (side + margin)) + 1) M.pos
  exact ⟨side, width, depth, by omega, by omega, by omega, dvd_mul_left _ _, dvd_mul_left _ _,
    dvd_mul_left _ _, by omega, (le_max_left _ _).trans (Nat.le_of_succ_le hW),
    (le_max_left _ _).trans (Nat.le_of_succ_le hD), (le_max_right _ _).trans (Nat.le_of_succ_le hW),
    (le_max_right _ _).trans (Nat.le_of_succ_le hD)⟩

end ContinuousRectangleTilings.ProjectedArray

/-! Finite geometric budgets selected before the physical schedule.
The source-width bound may depend on the already chosen collar height;
only the later spatial room bound depends on that source width. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray





theorem runRecodingCollarHeight_spec (M : ℕ+) (minimum central : ℕ) :
    0 < runRecodingCollarHeight M minimum central ∧
      (M : ℕ) ∣ runRecodingCollarHeight M minimum central ∧
      2 * (minimum + (M : ℕ)) + central ≤ runRecodingCollarHeight M minimum central := by
  have h : 2 * (minimum + (M : ℕ)) + central + 1 ≤ runRecodingCollarHeight M minimum central := by
    simpa only [runRecodingCollarHeight, Nat.mul_one] using
      Nat.mul_le_mul_left (2 * (minimum + (M : ℕ)) + central + 1) M.pos
  exact ⟨by omega, dvd_mul_left _ _, by omega⟩







end ContinuousRectangleTilings

end

/-! Reserve the two true recoding windows and their common collector
before choosing the physical event locations. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings



theorem exists_uniform_machineRecodingTiming (M : ℕ+) (H minimum central collectorMinimum : ℕ)
    (hH : (M : ℕ) ∣ H) :
    ∃ middle collar center : ℕ,
      H ≤ middle ∧
      0 < collar ∧ (M : ℕ) ∣ collar ∧ 2 * (minimum + (M : ℕ)) + central ≤ collar ∧
      0 < center ∧ (M : ℕ) ∣ center ∧ collectorMinimum ≤ center ∧ (M : ℕ) ∣ middle ∧
      ∀ start : ℤ, Nonempty (MachineRecodingTiming M start H middle collar center) := by
  obtain ⟨hpos, hdiv, hneed⟩ := runRecodingCollarHeight_spec M minimum central
  let collar := max H (runRecodingCollarHeight M minimum central)
  let center := (collectorMinimum + 1) * (M : ℕ)
  let middle := collar + center + collar
  have hc : 0 < collar := hpos.trans_le (le_max_right _ _)
  have hPerC : (M : ℕ) ∣ collar := by
    unfold collar
    rw [max_def]
    split
    · exact hdiv
    · exact hH
  have hDepth : collectorMinimum + 1 ≤ center := Nat.le_mul_of_pos_right _ M.pos
  have hCenter : 0 < center := (Nat.zero_lt_succ _).trans_le hDepth
  have hPerCenter : (M : ℕ) ∣ center := dvd_mul_left _ _
  have hMid : H ≤ middle := (show H ≤ collar from le_max_left _ _).trans ((Nat.le_add_right collar center).trans (Nat.le_add_right _ collar))
  refine ⟨middle, collar, center, hMid, hc, hPerC, hneed.trans (le_max_right _ _), hCenter,
    hPerCenter, (Nat.le_add_right _ _).trans hDepth, dvd_add (dvd_add hPerC hPerCenter) hPerC, ?_⟩
  intro start
  let a := start + (H : ℤ)
  let b := a + (collar : ℤ)
  let c := b + (center : ℤ)
  let d := c + (collar : ℤ)
  have hab : a ≤ b := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hcd : c ≤ d := le_add_of_nonneg_right (Int.natCast_nonneg _)
  let L : EventInterval := ⟨a, b, hab⟩
  let R : EventInterval := ⟨c, d, hcd⟩
  have hL : L.width = collar := by
    apply Int.ofNat_inj.mp
    rw [L.width_cast]
    change a + (collar : ℤ) - a = (collar : ℤ)
    ring
  have hR : R.width = collar := by
    apply Int.ofNat_inj.mp
    rw [R.width_cast]
    change c + (collar : ℤ) - c = (collar : ℤ)
    ring
  exact ⟨⟨L, R, rfl, hL, rfl, hR, by dsimp [a, b, c, d, middle, R]; push_cast; ring,
    by rw [hL, hR]⟩⟩

namespace ScheduledDirectionalMovie



end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

/-! The two recoding collars and the phase collector share the same
literal machine clock, even when one emitted family is empty. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_uniform_machineUnaryCollectorTiming (M : ℕ+) (H leftCount rightCount slot phaseNeed : ℕ)
    (hH : (M : ℕ) ∣ H) :
    ∃ middle collar center : ℕ,
      H ≤ middle ∧ 0 < collar ∧ (M : ℕ) ∣ collar ∧ (M : ℕ) ∣ middle ∧
      leftCount * slot ≤ collar ∧ rightCount * slot ≤ collar ∧
      ∀ start : ℤ, ∃ T : MachineRecodingTiming M start H middle collar center,
        ∃ C : LiteralMovieChronology T.left.upper T.right.lower M,
          C.count = 3 * (M : ℕ) ∧ ∀ k < C.count, phaseNeed ≤ (C.cell k).width := by
  obtain ⟨phaseSlot, _, hPhaseNeed, _, chooseChronology⟩ :=
    exists_uniformUnaryParkingChronology M phaseNeed
  let budget := max (leftCount * slot) (rightCount * slot)
  obtain ⟨middle, collar, center, hMiddle, hCollar, hCollarPeriod, hBudget, _, hCenterPeriod,
    hCenter, hMiddlePeriod, chooseTiming⟩ :=
    exists_uniform_machineRecodingTiming M H 0 budget (3 * (M : ℕ) * phaseSlot) hH
  have hBudget' : budget ≤ collar := (Nat.le_add_left _ _).trans hBudget
  refine ⟨middle, collar, center, hMiddle, hCollar, hCollarPeriod, hMiddlePeriod,
    (le_max_left _ _).trans hBudget', (le_max_right _ _).trans hBudget', ?_⟩
  intro start
  obtain ⟨T⟩ := chooseTiming start
  have hDifference : T.right.lower - T.left.upper = (center : ℤ) := by rw [T.right_lower]; ring
  have hPhase : T.right.lower ≡ T.left.upper [ZMOD (M : ℤ)] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [hDifference]
    exact Int.natCast_dvd_natCast.mpr hCenterPeriod
  have hFit : (((3 * (M : ℕ)) * phaseSlot : ℕ) : ℤ) ≤ T.right.lower - T.left.upper := by
    rw [hDifference]
    exact Int.ofNat_le.mpr hCenter
  obtain ⟨C, hCount, hSlots, _⟩ := chooseChronology (3 * (M : ℕ)) T.left.upper T.right.lower
    (Or.inl (Nat.mul_pos (by decide) M.pos)) hFit hPhase
  exact ⟨T, C, hCount, fun k hk => hPhaseNeed.trans (hSlots k hk)⟩

end ContinuousRectangleTilings

end

/-! Select the common bank around every actual physical wrapper and
the shared machine room before any event emits ports. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (W : ScheduledMovieRealization S)





theorem physicalBox_projected_short {g0 B0 G : ℕ}
    (hNative : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (p : ι) (hp : p ∈ I) : ∃ normal : Fin 3, ∀ j ≠ normal,
      (projectedLatticeBox (W.physicalBox p) movie).upper j -
        (projectedLatticeBox (W.physicalBox p) movie).lower j ≤ ((max B0 W.expansion : ℕ) : ℤ) := by
  cases h : (kind p).isBaseRun
  · rw [W.physicalBox_eq_native p h]
    refine ⟨0, fun j _ => ?_⟩
    have hCondition := (hNative p hp).side_condition
    have hWidth : (B p).upper (movie.succAbove j) - (B p).lower (movie.succAbove j) ≤ (B0 : ℤ) := by
      cases hKind : kind p with
      | bounded => rw [hKind] at hCondition; exact hCondition _
      | movieLong => rw [hKind] at hCondition; exact hCondition _ (Fin.succAbove_ne _ _)
      | baseRun axis transverse => simp [hKind, DirectionalHoleKind.isBaseRun] at h
    exact hWidth.trans (Int.ofNat_le.mpr (le_max_left _ _))
  · let r : PhysicalRunIndex I kind := ⟨p, hp, h⟩
    obtain ⟨normal, hNormal⟩ := Fin.exists_succAbove_eq (physicalRunAxis r).property
    have hBox : W.physicalBox p = (W.packet r).reserve := W.physicalBox_eq_run r
    rw [hBox]
    refine ⟨normal, fun j hj => ?_⟩
    have hn : movie.succAbove j ≠ (physicalRunAxis r).val :=
      fun e => hj (Fin.succAbove_right_injective (e.trans hNormal.symm))
    exact ((W.packet r).geometry.transverse_width (movie.succAbove j)
      (Fin.succAbove_ne _ _) hn).trans (Int.ofNat_le.mpr (le_max_right _ _))

end ContinuousRectangleTilings.ScheduledMovieRealization

namespace ContinuousRectangleTilings

theorem exists_uniform_preselectedBank_forActualMovie (mesh : ℕ+)
    (keys physicalCount side bound guard margin : ℕ) (hSide : (mesh : ℕ) ∣ side) :
    ∃ wide : ℕ, 0 < wide ∧
    ∀ {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (room : HalfOpenLatticeBox 3) (phase : Site 3) (K : Finset τ)
      (g0 B0 G : ℕ),
    K.card ≤ keys → I.card ≤ physicalCount → max B0 W.expansion ≤ bound →
    (∀ j, room.upper j - room.lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (∀ j, (wide : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    Nonempty (PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) K
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side guard margin) := by
  obtain ⟨wide, hWide, bank⟩ := exists_uniform_preselectedTransverseLanes mesh
    keys (physicalCount + 1) side bound guard margin hSide
  refine ⟨wide, hWide, ?_⟩
  intro ι τ _ P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W room phase K g0 B0 G hKeys hCount hSize hRoom hGeometry hLarge
  apply bank (projectedLatticeBox A movie) phase K _ (W.bankObstacle room) hKeys _ _ hLarge
  · simp only [ScheduledMovieRealization.bankObstacleKeys, Finset.card_disjSum, Finset.card_singleton]
    exact Nat.add_le_add_right hCount _
  · intro q hq
    cases q with
    | inl p =>
        have hp : p ∈ I := Finset.inl_mem_disjSum.mp hq
        obtain ⟨n, hn⟩ := W.physicalBox_projected_short hGeometry p hp
        exact ⟨n, fun j hj => (hn j hj).trans (Int.ofNat_le.mpr hSize)⟩
    | inr _ => exact ⟨0, fun j _ => hRoom j⟩

end ContinuousRectangleTilings

end

/-! Choose the full machine center clock after the true early export
counts, before any outside or machine port is physically revealed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

theorem ParkedCollectorCenterBudget.choose_complete_machineChronology
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    (H leftCount rightCount slot phaseFloor : ℕ) (hH : (M : ℕ) ∣ H) :
    ∃ middle collar center : ℕ,
      H ≤ middle ∧ (M : ℕ) ≤ collar ∧ (M : ℕ) ∣ collar ∧ (M : ℕ) ∣ middle ∧
      leftCount * slot ≤ collar ∧ rightCount * slot ≤ collar ∧
      ∀ start : ℤ, ∃ T : MachineRecodingTiming M start H middle collar center,
        ∃ C : LiteralMovieChronology T.left.upper T.right.lower M,
          let finish := start + ((H + middle + H : ℕ) : ℤ)
          C.count = 3 * (M : ℕ) ∧ C.height = center ∧
          start ≤ T.left.upper ∧ start ≡ T.left.upper [ZMOD (M : ℤ)] ∧
          -finish ≤ -T.right.lower ∧ -finish ≡ -T.right.lower [ZMOD (M : ℤ)] ∧
          ∀ k < C.count, max B.numerics.movieMinimum (max phaseFloor (minimum + (M : ℕ))) ≤ (C.cell k).width := by
  let need := max B.numerics.movieMinimum (max phaseFloor (minimum + (M : ℕ)))
  obtain ⟨middle, collar, center, hMid, hCollar, hCPeriod, hMPeriod, hSlotsL, hSlotsR, build⟩ :=
    exists_uniform_machineUnaryCollectorTiming M H leftCount rightCount slot need hH
  refine ⟨middle, collar, center, hMid, Nat.le_of_dvd hCollar hCPeriod, hCPeriod, hMPeriod, hSlotsL, hSlotsR, ?_⟩
  intro start
  obtain ⟨T, C, hCount, hSlots⟩ := build start
  have hLeft : T.left.upper - start = ((H + collar : ℕ) : ℤ) := by
    have hw := T.left.width_cast
    rw [T.left_width, T.left_lower] at hw
    push_cast
    omega
  have hRight : start + ((H + middle + H : ℕ) : ℤ) - T.right.lower = ((H + collar : ℕ) : ℤ) := by
    have hw := T.right.width_cast
    rw [T.right_width, T.right_upper] at hw
    push_cast at hw ⊢
    omega
  have hPer : (M : ℤ) ∣ ((H + collar : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_add hH hCPeriod)
  have hHeight : C.height = center := by
    apply Int.ofNat_inj.mp
    rw [C.height_cast, T.right_lower]
    ring
  refine ⟨T, C, hCount, hHeight, ?_, ?_, ?_, ?_, hSlots⟩
  · have h := Int.natCast_nonneg (H + collar)
    omega
  · exact Int.modEq_iff_dvd.mpr (hLeft.symm ▸ hPer)
  · change -(start + ((H + middle + H : ℕ) : ℤ)) ≤ -T.right.lower
    have h := Int.natCast_nonneg (H + collar)
    omega
  · apply Int.modEq_iff_dvd.mpr
    change (M : ℤ) ∣ -T.right.lower - (-(start + ((H + middle + H : ℕ) : ℤ)))
    rw [show -T.right.lower - (-(start + ((H + middle + H : ℕ) : ℤ))) =
      start + ((H + middle + H : ℕ) : ℤ) - T.right.lower by ring, hRight]
    exact hPer

end ContinuousRectangleTilings

end

/-! Reserve three full-normal compartments before assigning individual
lane addresses. Increasing the number of addresses only widens the
compartments and does not add exterior chart obstacles. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

theorem exists_fineBank_in_compartments
    {τ κ : Type} [Fintype τ] {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {wide guard margin side : ℕ}
    (outerBank : PreselectedTransverseLanes mesh phase A (Finset.univ : Finset Unit) J O wide guard margin)
    (hSide : (mesh : ℕ) ∣ side)
    (hRoom : (Fintype.card τ + 1) * (side + (mesh : ℕ) * guard) ≤ wide) :
    ∃ L : PreselectedTransverseLanes mesh phase A (Finset.univ : Finset τ) J O side guard margin,
      ∀ p : τ × Fin 3, (L.box p).IsNestedIn (outerBank.box ((), p.2)) := by
  let e : τ ≃ Fin (Fintype.card τ) := Fintype.equivFin τ
  let pitch := side + (mesh : ℕ) * guard
  let offset (p : τ) := (e p).val * pitch
  let strip (n : Fin 3) := n.succAbove (0 : Fin 2)
  let house (n : Fin 3) := outerBank.box ((), n)
  let step (p : τ × Fin 3) (j : Fin 3) : ℕ := if j = strip p.2 then offset p.1 else 0
  let lower (p : τ × Fin 3) (j : Fin 3) := (house p.2).lower j + (step p j : ℤ)
  let fine (p : τ × Fin 3) : HalfOpenLatticeBox 3 :=
    ⟨lower p, fun j => if j = p.2 then (house p.2).upper j else lower p j + (side : ℤ)⟩
  have hStrip (n : Fin 3) : strip n ≠ n := Fin.succAbove_ne n 0
  have hPitch : (mesh : ℕ) ∣ pitch := dvd_add hSide (dvd_mul_right _ _)
  have hStep (p : τ × Fin 3) (j : Fin 3) : (mesh : ℕ) ∣ step p j := by
    by_cases h : j = strip p.2
    · simp only [step, if_pos h, offset]
      exact dvd_mul_of_dvd_right hPitch _
    · simp only [step, if_neg h, dvd_zero]
  have hSpace : side + guard ≤ pitch :=
    Nat.add_le_add_left (Nat.le_mul_of_pos_left guard mesh.pos) side
  have hLength (p : τ) : offset p + side ≤ wide := by
    have hSmall : side ≤ pitch := (Nat.le_add_right _ _).trans hSpace
    calc
      offset p + side ≤ ((e p).val + 1) * pitch := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left hSmall _
      _ ≤ (Fintype.card τ + 1) * pitch :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (e p).isLt.le 1)
      _ ≤ wide := hRoom
  have hFine (p : τ × Fin 3) : (fine p).IsNestedIn (house p.2) := by
    intro j
    by_cases hj : j = p.2
    · subst j
      have h := outerBank.nested ((), p.2) (Finset.mem_univ ()) p.2
      have hn := h.2.1
      have he : p.2 ≠ strip p.2 := (hStrip p.2).symm
      simpa only [fine, lower, step, if_neg he, if_pos rfl, Nat.cast_zero, add_zero] using
        (show (house p.2).lower p.2 ≤ (house p.2).lower p.2 ∧
          (house p.2).lower p.2 ≤ (house p.2).upper p.2 ∧
          (house p.2).upper p.2 ≤ (house p.2).upper p.2 from ⟨le_rfl, hn, le_rfl⟩)
    · have hs : step p j ≤ offset p.1 := by
        unfold step
        split <;> omega
      have hCast : (step p j : ℤ) + (side : ℤ) ≤ wide := by
        exact_mod_cast (Nat.add_le_add_right hs side).trans (hLength p.1)
      have hw := outerBank.transverse_width ((), p.2) (Finset.mem_univ ()) j hj
      have hN := Int.natCast_nonneg (step p j)
      have hS := Int.natCast_nonneg side
      simp only [fine, lower, if_neg hj]
      change (house p.2).lower j ≤ _ ∧ _ ≤ _ ∧ _ ≤ (house p.2).upper j
      change (house p.2).upper j - (house p.2).lower j = (wide : ℤ) at hw
      exact ⟨by omega, by omega, by omega⟩
  have hSpaceBetween {p q : τ} (h : (e p).val < (e q).val) :
      (offset p : ℤ) + (side : ℤ) + (guard : ℤ) ≤ (offset q : ℤ) := by
    have hn : offset p + side + guard ≤ offset q := by
      calc
        _ ≤ ((e p).val + 1) * pitch := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          exact Nat.add_le_add_left hSpace _
        _ ≤ (e q).val * pitch := Nat.mul_le_mul_right _ h
    exact_mod_cast hn
  let L : PreselectedTransverseLanes mesh phase A (Finset.univ : Finset τ) J O side guard margin := {
    box := fine
    nested := by
      intro p _ j
      obtain ⟨hl, _, hu⟩ := outerBank.nested ((), p.2) (Finset.mem_univ ()) j
      exact ⟨hl.trans (hFine p j).1, (hFine p j).2.1, (hFine p j).2.2.trans hu⟩
    normal_lower := by
      intro p _
      simpa only [fine, lower, step, if_neg (hStrip p.2).symm, Nat.cast_zero, add_zero, house] using
        outerBank.normal_lower ((), p.2) (Finset.mem_univ ())
    normal_upper := by
      intro p _
      simpa only [fine, if_pos rfl, house] using outerBank.normal_upper ((), p.2) (Finset.mem_univ ())
    transverse_width := by
      intro p _ j hj
      simp only [fine, if_neg hj, add_sub_cancel_left]
    transverse_phase := by
      intro p _ j hj
      have hOld := (outerBank.transverse_phase ((), p.2) (Finset.mem_univ ()) j hj).1
      have hZero : (step p j : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (hStep p j))
      have hSize : (side : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hSide)
      have hLower : lower p j ≡ phase j [ZMOD (mesh : ℤ)] := by
        simpa only [lower, house, add_zero] using hOld.add hZero
      exact ⟨hLower, by simpa only [fine, if_neg hj, add_zero] using hLower.add hSize⟩
    transverse_margin := by
      intro p _ j hj
      obtain ⟨hl, hu⟩ := outerBank.transverse_margin ((), p.2) (Finset.mem_univ ()) j hj
      have hf := (hFine p j).2.2
      exact ⟨hl.trans (hFine p j).1, by change (house p.2).upper j + _ ≤ _ at hu; omega⟩
    clears_obstacles := by
      intro p _ q hq
      exact (outerBank.clears_obstacles ((), p.2) (Finset.mem_univ ()) q hq).mono_endpoints
        (fun j => ⟨(hFine p j).1, (hFine p j).2.2⟩)
    separated := by
      intro p _ q _ hne
      by_cases hn : p.2 = q.2
      · have hkeys : (e p.1).val ≠ (e q.1).val :=
          fun h => hne (Prod.ext (e.injective (Fin.ext h)) hn)
        let j := strip p.2
        have hpj : j ≠ p.2 := hStrip p.2
        have hjp : j = strip p.2 := rfl
        rcases lt_or_gt_of_ne hkeys with h | h
        · refine ⟨j, Or.inl ?_⟩
          have hs := hSpaceBetween h
          simp only [fine, lower, step, if_neg hpj, if_pos hjp, ← hn]
          omega
        · refine ⟨j, Or.inr ?_⟩
          have hs := hSpaceBetween h
          simp only [fine, lower, step, if_neg hpj, if_pos hjp, ← hn]
          omega
      · have hi (n : Fin 3) : ((), n) ∈ (Finset.univ : Finset Unit).product Finset.univ :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        have h := outerBank.separated (hi p.2) (hi q.2)
          (fun he => hn (congrArg (fun t : Unit × Fin 3 => t.2) he))
        have hp := h.mono_endpoints (A := fine p) (fun j => ⟨(hFine p j).1, (hFine p j).2.2⟩)
        exact (hp.symm.mono_endpoints (A := fine q) (fun j => ⟨(hFine q j).1, (hFine q j).2.2⟩)).symm
  }
  exact ⟨L, hFine⟩

end ContinuousRectangleTilings.PreselectedTransverseLanes

namespace ContinuousRectangleTilings

theorem exists_uniform_movie_compartmentBank (mesh : ℕ+)
    (keyCount physicalCount side bound guard margin : ℕ) (hSide : (mesh : ℕ) ∣ side) :
    let compartmentSide := (keyCount + 1) * (side + (mesh : ℕ) * guard)
    ∃ wide : ℕ, 0 < wide ∧
    ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (room : HalfOpenLatticeBox 3) (phase : Site 3) (g0 B0 G : ℕ),
    Fintype.card τ ≤ keyCount → I.card ≤ physicalCount → max B0 W.expansion ≤ bound →
    (∀ j, room.upper j - room.lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (∀ j, (wide : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    ∃ outerBank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie)
      (Finset.univ : Finset Unit) (ScheduledMovieRealization.bankObstacleKeys I)
      (W.bankObstacle room) compartmentSide guard margin,
    ∃ fineBank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie)
      (Finset.univ : Finset τ) (ScheduledMovieRealization.bankObstacleKeys I)
      (W.bankObstacle room) side guard margin,
      ∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2)) := by
  intro compartmentSide
  have hWideSide : (mesh : ℕ) ∣ compartmentSide :=
    dvd_mul_of_dvd_right (dvd_add hSide (dvd_mul_right _ _)) _
  obtain ⟨wide, hWide, build⟩ := exists_uniform_preselectedBank_forActualMovie mesh 1
    physicalCount compartmentSide bound guard margin hWideSide
  refine ⟨wide, hWide, ?_⟩
  intro ι τ _ _ P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W room phase g0 B0 G hKeys hCount hSize hRoom hGeom hLarge
  obtain ⟨outerBank⟩ := build W room phase (Finset.univ : Finset Unit) g0 B0 G
    (by simp) hCount hSize hRoom hGeom hLarge
  have hSlots : (Fintype.card τ + 1) * (side + (mesh : ℕ) * guard) ≤ compartmentSide :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hKeys _)
  obtain ⟨fineBank, hFine⟩ := outerBank.exists_fineBank_in_compartments hSide hSlots
  exact ⟨outerBank, fineBank, hFine⟩

end ContinuousRectangleTilings

end

/-! Select the physical dimensions of a common endpoint grid before its
late exterior and parking guards. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

/-- The chosen widths are independent of the eventual clearances from
ambient walls and obstacles. These clearances may use the exact width of
the machine when the exterior's enclosure budget is selected. -/
theorem exists_uniform_sharedMovieEndpointGrid_dimensionsFirst (M : ℕ+) (events count bound sideFloor widthFloor margin : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧ (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      sideFloor ≤ side ∧ widthFloor ≤ width ∧ widthFloor ≤ depth ∧
    ∀ outerMargin guard : ℕ, ∃ required : ℕ,
    ∀ {ι : Type} (A : HalfOpenLatticeBox 3) (I : Finset ι) (O : ι → HalfOpenLatticeBox 3),
    I.card ≤ count → (∀ j, (required : ℤ) ≤ A.upper j - A.lower j) →
    (∀ r ∈ I, ∀ j, (O r).lower j ≤ (O r).upper j) →
    (∀ r ∈ I, ∃ j, (O r).upper j - (O r).lower j ≤ (bound : ℤ)) →
    Nonempty (SharedMovieEndpointGrid M events A I O side width depth margin outerMargin guard) := by
  let n := Fintype.card (MovieEndpointTag M events)
  let e := Fintype.equivFin (MovieEndpointTag M events)
  let row : Fin n → Fin ((M : ℕ) + 1) := movieEndpointRow ∘ e.symm
  let col : Fin n → Fin ((M : ℕ) + 1) := movieEndpointColumn ∘ e.symm
  obtain ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsf, hwf, hdf, hSize, hDepth⟩ :=
    exists_arrayMachine_periodicDimensions M n sideFloor widthFloor margin
  refine ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsf, hwf, hdf, ?_⟩
  intro outerMargin guard
  let length : Fin 3 → ℕ := ![((M : ℕ) + 1) * width, ((M : ℕ) + 1) * width, depth]
  let need := fun j => (count + 1) * ((length j + bound + 2 * guard + 1) * (M : ℕ)) + 2 * outerMargin
  let required := (Finset.univ : Finset (Fin 3)).sup need
  refine ⟨required, ?_⟩
  intro ι A I O hCount hAvailable hOrder hShort
  have hFits (j : Fin 3) :
      ((((I.card + 1) * ((length j + bound + 2 * guard + 1) * (M : ℕ)) : ℕ)) : ℤ)
        + 2 * (outerMargin : ℤ) ≤ A.upper j - A.lower j := by
    have hSm : (I.card + 1) * ((length j + bound + 2 * guard + 1) * (M : ℕ)) + 2 * outerMargin ≤ need j :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hCount)) _
    have hReq := hSm.trans (Finset.le_sup (f := need) (Finset.mem_univ j))
    exact (by exact_mod_cast hReq : _ ≤ (required : ℤ)).trans (hAvailable j)
  obtain ⟨B, rooms, hB, hDims, hWall, hAvoid, hSizes, hNested, hStrips, hApart⟩ :=
    exists_clearArrayMachineEndpointGrid A I O M (M + 1) (M + 1) width depth side margin outerMargin guard bound n
      row col (Nat.succ_pos _) (Nat.succ_pos _) hw hd hwM hdM hs hsM hSize hDepth hOrder hShort hFits
  refine ⟨⟨B, rooms ∘ e, hB, ?_, hDims 2, ?_, hWall, hAvoid,
    fun p j => hSizes (e p) j, fun p => hNested (e p), ?_, fun i j hne => hApart (e.injective.ne hne)⟩⟩
  · intro j hj
    fin_cases j
    · change B.upper (0 : Fin 3) = B.lower 0 + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)
      have hb : B.upper 0 - B.lower 0 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ) := hDims 0
      rw [Nat.cast_mul] at hb
      exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)
    · change B.upper (1 : Fin 3) = B.lower 1 + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)
      have hb : B.upper 1 - B.lower 1 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ) := hDims 1
      rw [Nat.cast_mul] at hb
      exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)
    · exact (hj rfl).elim
  · intro j
    rw [hDims]
    apply Int.natCast_dvd_natCast.mpr
    fin_cases j
    · exact hwM.trans (dvd_mul_left _ _)
    · exact hwM.trans (dvd_mul_left _ _)
    · exact hdM
  · intro t j S hS
    apply hStrips (e t) j S
    simpa only [row, col, Function.comp_apply, Equiv.symm_apply_apply] using hS

end ContinuousRectangleTilings.ProjectedArray

end

/-! Choose one shared machine, outer parking compartments, and fine
addresses before the original event sources are revealed. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace PreselectedTransverseLanes

variable {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}



end PreselectedTransverseLanes





theorem exists_realizedMovieRoomBank_dimensionsFirst (M : ℕ+)
    (events bankCount physicalCount physicalBound endpointFloor machineFloor roomMargin : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧ (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      endpointFloor ≤ side ∧ machineFloor ≤ width ∧ machineFloor ≤ depth ∧
    ∀ (mesh : ℕ+) (bankSide bankGuard bankMargin outerMargin reserveGap : ℕ),
      (mesh : ℕ) ∣ bankSide →
      let bankRoom := (bankCount + 1) * (bankSide + (mesh : ℕ) * bankGuard)
      let machineBound := ((M : ℕ) + 1) * width + depth
      ∃ ambientNeed : ℕ, 0 < ambientNeed ∧
    ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (phase : Site 3) (g0 B0 G₀ : ℕ),
    Fintype.card τ ≤ bankCount → I.card ≤ physicalCount → max B0 W.expansion ≤ physicalBound →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G₀ (kind p)) →
    (∀ j, (ambientNeed : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    let base := projectedLatticeBox A movie
    let physical (p : ι) := projectedLatticeBox (W.physicalBox p) movie
    ∃ G : SharedMovieEndpointGrid M events base I physical side width depth roomMargin outerMargin reserveGap,
    ∃ outerBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankRoom bankGuard bankMargin,
    ∃ fineBank : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset τ)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGuard bankMargin,
      (∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2))) ∧
      ∀ j, (machineFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
        G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ) := by
  obtain ⟨side, width, depth, hs, hw, hd, hsP, hwP, hdP, hsFloor, hwFloor, hdFloor, makeGrid⟩ :=
    exists_uniform_sharedMovieEndpointGrid_dimensionsFirst M events physicalCount physicalBound endpointFloor machineFloor roomMargin
  refine ⟨side, width, depth, hs, hw, hd, hsP, hwP, hdP, hsFloor, hwFloor, hdFloor, ?_⟩
  intro mesh bankSide bankGuard bankMargin outerMargin reserveGap hSide bankRoom machineBound
  obtain ⟨machineNeed, makeGrid⟩ := makeGrid outerMargin reserveGap
  let bound := max physicalBound machineBound
  obtain ⟨bankNeed, hBankNeed, makeBank⟩ := exists_uniform_movie_compartmentBank mesh bankCount physicalCount
    bankSide bound bankGuard bankMargin hSide
  refine ⟨max machineNeed bankNeed, hBankNeed.trans_le (le_max_right _ _), ?_⟩
  intro ι τ _ _ P A I B movie kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W phase g0 B0 G₀ hKeys hCount hBound hGeom hLarge base physical
  have hOrd (p : ι) (hp : p ∈ I) (j : Fin 3) : (physical p).lower j ≤ (physical p).upper j :=
    (W.physicalBox_nested (fun p hp => (hGeom p hp).nested) p hp (movie.succAbove j)).2.1
  have hShort (p : ι) (hp : p ∈ I) : ∃ j, (physical p).upper j - (physical p).lower j ≤ (physicalBound : ℤ) := by
    obtain ⟨n, hn⟩ := W.physicalBox_projected_short hGeom p hp
    exact ⟨n.succAbove 0, (hn _ (Fin.succAbove_ne _ _)).trans (Int.ofNat_le.mpr hBound)⟩
  obtain ⟨G⟩ := makeGrid base I physical hCount
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hLarge j)) hOrd hShort
  have hMachine (j : Fin 3) : (machineFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
      G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ) := by
    by_cases hj : j = 2
    · rw [hj, G.depthSize]
      exact ⟨Int.ofNat_le.mpr hdFloor, Int.ofNat_le.mpr (Nat.le_add_left _ _)⟩
    · rw [G.lateralSize j hj, add_sub_cancel_left]
      have h₁ : width ≤ ((M : ℕ) + 1) * width := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h₂ : ((M : ℕ) + 1) * width ≤ machineBound := Nat.le_add_right _ _
      exact ⟨by exact_mod_cast hwFloor.trans h₁, by exact_mod_cast h₂⟩
  obtain ⟨outerBank, fineBank, hFine⟩ := makeBank (τ := τ) W G.machine phase g0 B0 G₀ hKeys hCount
    (hBound.trans (le_max_left _ _)) (fun j => (hMachine j).2.trans (Int.ofNat_le.mpr (le_max_right _ _)))
    hGeom (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hLarge j))
  exact ⟨G, outerBank, fineBank, hFine, hMachine⟩

end ContinuousRectangleTilings

end

/-! Read the count-first machine and the outside bounds into the
width-first scheduler without inspecting any actual event sources. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideMovieScalars



















end ActualOutsideMovieScalars



theorem ActualMachineTiming.choose {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (E : ActualMachineEarlyScalars) {cutoff capMinimum a physicalBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
      physicalBound E.rawBound physicalCount sourceCount kb oldFat oldClear)
    (hH : (M : ℕ) ∣ E.stageHeight) (exportBound : ℕ) :
    Nonempty (ActualMachineTiming M E exportBound B.numerics.movieMinimum) := by
  let ports := ActualMachineEarlyScalars.machineExportCount M exportBound
  obtain ⟨middle, collar, center, hMid, hMin, hColP, hMidP, hPorts, _, hClock⟩ :=
    B.choose_complete_machineChronology E.stageHeight ports ports E.slot B.numerics.movieMinimum hH
  refine ⟨⟨middle, collar, center, hMid, hMin, hColP, hMidP, hPorts, ?_⟩⟩
  intro start
  obtain ⟨T, C, hCount, hHeight, hLeft, hLeftP, hRight, hRightP, hWidths⟩ := hClock start
  exact ⟨T, C, hCount, hHeight, hLeft, hLeftP, hRight, hRightP, fun k hk => (le_max_right _ _).trans (hWidths k hk)⟩



theorem ActualMachineTiming.realizedMovieSizing_bounds
    {M : ℕ+} (E : ActualMachineEarlyScalars) {exportBound phaseFloor : ℕ}
    (T : ActualMachineTiming M E exportBound phaseFloor) (hH : 0 < E.stageHeight) (hPeriod : (M : ℕ) ∣ E.stageHeight)
    (F : ActualOutsideMovieScalars) (baseMinimum additionalGap clearanceNeed ambientNeed : ℕ)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor) (K : ℕ) :
    let B := T.realizedMovieSizing E hH hPeriod F baseMinimum additionalGap clearanceNeed ambientNeed early
    baseMinimum ≤ B.basePadding ∧ B.length = E.fullMovieLength T.middle ∧
      F.portsPerCell early K = B.localCount K ∧ additionalGap ≤ B.gap K ∧
      clearanceNeed ≤ B.clearanceFloor ∧ ambientNeed ≤ B.sizeFloor := by
  intro B
  exact ⟨(le_max_left _ _).trans (le_max_right _ _), rfl, rfl,
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _, le_max_right _ _⟩

end ContinuousRectangleTilings

end

/-! The actual machine dimensions determine the late room and bank
thresholds. The width-first scheduler can choose an ambient box only
after those thresholds have been computed. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideRoomFloors







end ActualOutsideRoomFloors



namespace ActualMachineGridBankScalars







theorem choose_bank_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    (bankMesh : ℕ) ∣ B.bankSide ∧ 0 < B.bankSide ∧ E.rawBound + (M : ℕ) + 2 * B.slack ≤ B.bankSide ∧
      F.laneGap ≤ B.slack ∧ B.reserveGap ≤ B.bankGap ∧
      2 * B.grow + 1 ≤ B.reserveGap ∧ 4 * B.exteriorMesh + B.grow + 1 ≤ B.reserveGap ∧
      centerGuard ≤ B.reserveGap ∧ L.sourceGap ≤ (B.reserveGap : ℤ) ∧
      4 * B.exteriorMesh ≤ B.bankMargin ∧ centerGuard ≤ B.bankMargin ∧ E.clearance ≤ B.bankMargin ∧
      4 * B.exteriorMesh ≤ B.outerMargin ∧ centerGuard ≤ B.outerMargin ∧
      max L.guard (E.clearance : ℤ) ≤ (B.outerMargin : ℤ) := by
  intro B
  have hSupport : max F.laneSide (E.rawBound + (M : ℕ) + 2 * B.slack) + 1 ≤ B.bankSide :=
    Nat.le_mul_of_pos_left _ bankMesh.pos
  have hGapL : L.sourceGap.toNat ≤ B.reserveGap :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hWallL : L.guard.toNat ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hWallEarly : E.clearance ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨dvd_mul_right _ _, (Nat.succ_pos _).trans_le hSupport,
    (le_max_right _ _).trans ((Nat.le_succ _).trans hSupport), le_max_right _ _, le_max_right _ _,
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans (le_max_right _ _), ?_,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  · have h := Int.ofNat_le.mpr hGapL
    omega
  · exact max_le (by have h := Int.ofNat_le.mpr hWallL; omega) (Int.ofNat_le.mpr hWallEarly)





end ActualMachineGridBankScalars

theorem exists_actualMachineRoomBank_dimensionsFirst
    (M : ℕ+) (E : ActualMachineEarlyScalars) (Lc : ActualMachineCollarScalars)
    (F : ActualOutsideRoomFloors) (scale arrayGap arrayRoom trackCount K bankCount physicalBound : ℕ) :
    ∃ side width depth : ℕ,
      0 < side ∧ 0 < width ∧ 0 < depth ∧ (M : ℕ) ∣ side ∧ (M : ℕ) ∣ width ∧ (M : ℕ) ∣ depth ∧
      F.endpointNeed M scale arrayGap ≤ side ∧ F.machineNeed M E Lc scale arrayGap arrayRoom trackCount ≤ width ∧
      F.machineNeed M E Lc scale arrayGap arrayRoom trackCount ≤ depth ∧
    ∀ (bankMesh : ℕ+) (oldBound exteriorFat exteriorClearance centerGuard centerAmbient : ℕ),
    let data := ActualMachineGridBankScalars.choose M bankMesh E Lc F oldBound width depth
      exteriorFat exteriorClearance centerGuard centerAmbient
    let bankRoom := (bankCount + 1) * (data.bankSide + (bankMesh : ℕ) * data.bankGap)
    let machineBound := ((M : ℕ) + 1) * width + depth
    ∃ ambientNeed : ℕ, 0 < ambientNeed ∧ data.ambient ≤ ambientNeed ∧
    ∀ {ι τ : Type} [DecidableEq ι] [Fintype τ] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
      {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
      (W : ScheduledMovieRealization S) (phase : Site 3) (g0 B0 G₀ : ℕ),
    Fintype.card τ ≤ bankCount → I.card ≤ K → max B0 W.expansion ≤ physicalBound →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G₀ (kind p)) →
    (∀ j, (ambientNeed : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) →
    let base := projectedLatticeBox A movie
    let physical (p : ι) := projectedLatticeBox (W.physicalBox p) movie
    ∃ G : SharedMovieEndpointGrid M (ActualOutsideMovieScalars.eventSlots K) base I physical side width depth
      (F.roomMarginNeed arrayGap) data.outerMargin data.reserveGap,
    ∃ outerBank : PreselectedTransverseLanes bankMesh phase base (Finset.univ : Finset Unit)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) bankRoom data.bankGap data.bankMargin,
    ∃ fineBank : PreselectedTransverseLanes bankMesh phase base (Finset.univ : Finset τ)
      (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle G.machine) data.bankSide data.bankGap data.bankMargin,
      (∀ p, (fineBank.box p).IsNestedIn (outerBank.box ((), p.2))) ∧
      ∀ j, (F.machineNeed M E Lc scale arrayGap arrayRoom trackCount : ℤ) ≤ G.machine.upper j - G.machine.lower j ∧
        G.machine.upper j - G.machine.lower j ≤ (machineBound : ℤ) := by
  obtain ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsNeed, hwNeed, hdNeed, build⟩ :=
    exists_realizedMovieRoomBank_dimensionsFirst M (ActualOutsideMovieScalars.eventSlots K) bankCount K physicalBound
      (F.endpointNeed M scale arrayGap) (F.machineNeed M E Lc scale arrayGap arrayRoom trackCount) (F.roomMarginNeed arrayGap)
  refine ⟨side, width, depth, hs, hw, hd, hsM, hwM, hdM, hsNeed, hwNeed, hdNeed, ?_⟩
  intro bankMesh oldBound exteriorFat exteriorClearance centerGuard centerAmbient data bankRoom machineBound
  have hBank := (ActualMachineGridBankScalars.choose_bank_bounds M bankMesh E Lc F oldBound width depth
    exteriorFat exteriorClearance centerGuard centerAmbient).1
  obtain ⟨need, hn, build⟩ := build bankMesh data.bankSide data.bankGap data.bankMargin data.outerMargin data.reserveGap hBank
  refine ⟨max need data.ambient, hn.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro ι τ _ _ P A I B movie kind bottom top length gap countBound maxWidth oldExpansion oldA oldK S
    W phase g0 B0 G₀ hKeys hCount hBound hGeom hAmbient
  exact build W phase g0 B0 G₀ hKeys hCount hBound hGeom
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hAmbient j))

end ContinuousRectangleTilings

end

/-! Collect the actual post-count machine choices in scheduler order.
The ambient box and literal outside sources are supplied only after all
compile, parking and clock thresholds have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical





theorem ActualMovieMachinePlan.choose_with_selectedStages_p2mProof_092c376cc57d
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} (mesh : ℕ+)
    {floor : MovieEarlyFloors} (early : MovieEarlySizes M floor)
    (E : ActualMachineEarlyScalars) (F : ActualOutsideMovieScalars) (rooms : ActualOutsideRoomFloors)
    (K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap : ℕ) (kb oldFat oldClear : Fin 3 → ℕ)
    (hH : 0 < E.stageHeight) (hHPeriod : (M : ℕ) ∣ E.stageHeight)
    (trackCount exportBound : ℕ)
    (hFaces : ∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
      MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
        exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth)
    (hExterior : ∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance)
    (centerBudget : ParkedCollectorCenterBudget P M movie cutoff E.terminalWidth capMinimum a E.rawBound E.phasePad
      (max B0 (scale * (M : ℕ))) E.rawBound (K + trackCount) (F.collectorSourceCount early K exportBound) kb oldFat oldClear)
    (collars : ActualMachineCollarScalars) (hCG : 0 < collars.guard)
    (hCW : 0 < collars.width) (hCH : 0 < collars.height)
    (hCS : collars.sourceGap = max (collars.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ))
    (solveCollars : RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
      scale (max B0 (scale * (M : ℕ))) (K + trackCount) (F.collectorSourceCount early K exportBound)
      trackCount collars.roomGap collars.roomFloor collars.guard collars.width collars.height collars.sourceGap)
    (trackSpace arrayGap arrayRoom : ℕ)
    (hRequested : requestedSpace ≤ trackSpace) (hCenterSpace : centerBudget.numerics.sourceGuard ≤ trackSpace)
    (hCollarGap : collars.sourceGap ≤ (trackSpace : ℤ)) (hZeroGap : collars.roomGap ≤ trackSpace)
    (buildMachine : OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale
      (F.arrayCount K) trackCount exportBound trackSpace arrayGap arrayRoom (E.originalGuard : ℤ)) :
    ∃ plan : ActualMovieMachinePlan P M mesh movie early E F rooms
      K B0 scale cutoff capMinimum a baseMinimum requestedSpace additionalGap kb oldFat oldClear,
      plan.trackCount = trackCount ∧ plan.exportBound = exportBound ∧ plan.arrayGap = arrayGap ∧
      HEq plan.budget centerBudget ∧
      plan.budget.numerics.sourceGuard = centerBudget.numerics.sourceGuard ∧
      plan.budget.spineMinimum = centerBudget.spineMinimum := by
  obtain ⟨clock⟩ := ActualMachineTiming.choose E centerBudget hHPeriod exportBound
  obtain ⟨fat, clearance, hFat, hClearance, solveExterior⟩ := hExterior (F.bankCount early K) K B0
  let base := max early.padding (max baseMinimum F.basePadding)
  let wrappedWidth := B0 + 2 * base + (M : ℕ)
  let physicalRoomBound := max B0 wrappedWidth
  obtain ⟨side, width, depth, hSide, hWidth, hDepth, hsM, hwM, hdM, hs, hw, hd, grid⟩ :=
    exists_actualMachineRoomBank_dimensionsFirst M E collars rooms scale arrayGap arrayRoom trackCount
      K (F.bankCount early K) physicalRoomBound
  let s := ActualMachineGridBankScalars.choose M mesh E collars rooms B0 width depth fat clearance
    centerBudget.numerics.sourceGuard centerBudget.numerics.ambientMinimum
  obtain ⟨bankRoom, hBankRoom, hRoomGeometry, buildGrid⟩ :=
    grid mesh B0 fat clearance centerBudget.numerics.sourceGuard centerBudget.numerics.ambientMinimum
  let obstacleBound := max physicalRoomBound (max (((M : ℕ) + 1) * width + depth) E.rawBound)
  obtain ⟨faceRoom, hFaceRoom, buildFaces⟩ := hFaces exportBound (K + 1 + F.bankCount early K)
    E.rawBound obstacleBound s.bankGap s.bankMargin
  let ambient := max bankRoom faceRoom
  let schedule := clock.realizedMovieSizing E hH hHPeriod F baseMinimum additionalGap s.clearance ambient early
  have hAmbient : 0 < ambient := hBankRoom.trans_le (le_max_left _ _)
  have hSchedule := clock.realizedMovieSizing_bounds E hH hHPeriod F baseMinimum additionalGap s.clearance ambient early K
  exact ⟨{
    trackCount := trackCount
    exportBound := exportBound
    budget := centerBudget
    clock := clock
    collars := collars
    collarGuardPos := hCG
    collarWidthPos := hCW
    collarHeightPos := hCH
    collarSourceGap := hCS
    trackSpace := trackSpace
    sourceSpace := hRequested
    centerSpace := hCenterSpace
    collarSpace := hCollarGap
    zeroPortGap := hZeroGap
    arrayGap := arrayGap
    arrayRoom := arrayRoom
    buildMachine := buildMachine
    solveCollars := solveCollars
    exteriorFat := fat
    exteriorClearance := clearance
    exteriorFatPos := hFat
    exteriorClearancePos := hClearance
    solveExterior := solveExterior
    side := side
    width := width
    depth := depth
    sidePos := hSide
    widthPos := hWidth
    depthPos := hDepth
    sidePeriod := hsM
    widthPeriod := hwM
    depthPeriod := hdM
    sideLarge := hs
    widthLarge := hw
    depthLarge := hd
    spatial := s
    spatial_eq := rfl
    faceRoom := faceRoom
    faceRoomPos := hFaceRoom
    bankRoom := bankRoom
    bankRoomPos := hBankRoom
    ambient := ambient
    ambient_pos := hAmbient
    ambientBank := le_max_left _ _
    ambientFace := le_max_right _ _
    ambientGeometry := hRoomGeometry.trans (le_max_left _ _)
    schedule := schedule
    scheduleWork := rfl
    scheduleClock := hSchedule.2.1
    schedulePadding := rfl
    scheduleGap := hSchedule.2.2.2.1
    scheduleSources := hSchedule.2.2.1
    scheduleClearance := hSchedule.2.2.2.2.1
    scheduleAmbient := hSchedule.2.2.2.2.2
    buildGridAndBank := buildGrid
    buildFaces := buildFaces }, rfl, rfl, rfl, HEq.rfl, rfl, rfl⟩





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualMovieMachinePlan.choose_with_selectedStages_p2mProof_092c376cc57d := @ContinuousRectangleTilings.ActualMovieMachinePlan.choose_with_selectedStages_p2mProof_092c376cc57d
