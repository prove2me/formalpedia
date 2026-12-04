-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveInsetCapFourCellRelay_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:26:13.145653+00:00
-- url     : https://prove2.me/submissions/6a3586ca-0187-48d6-b739-a39aa63a845e

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_08.hex_a7.Def_RectangleTilingsPhaseCapCellOutlet
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_a7.hex_80.Def_RectangleTilingsFixedReceiverBuffer
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Theorems.hex_ed.hex_8e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveProjectedWindowOutlet_three
import Theorems.hex_6e.hex_e3.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_relayActualCapOutlet_three
import Theorems.hex_1c.hex_b6.Thm_ContinuousRectangleTilings_ExteriorFatChart_closedFace_of_full_obstacle

/-! A fixed-depth cap source and its narrow inward producer rib retain
literal endpoints. The fixed buffer and the late receiver form one prism. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings





theorem inwardCapPrism_buffer (cut : ℤ) (oldHeight buffer : ℕ) (reflected : Bool) (E : HalfOpenLatticeBox 2) :
    fixedReceiverBuffer (inwardCapPrism cut oldHeight reflected E) 0 reflected buffer =
      inwardCapPrism cut (oldHeight + buffer) reflected E := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun _ => ?_) j <;>
    cases reflected <;>
    simp [inwardCapPrism, fixedReceiverBuffer, tailPrismBox, HalfOpenLatticeBox.axisSlab, Nat.cast_add] <;> ring











end ContinuousRectangleTilings

end

/-! A cap corner emits from the literal subwindow in the aligned inner
base. Its old packet gap and positive depth are chosen early. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_insetPhaseCapPackets_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ gap height : ℕ, clear ≤ gap → a * (M : ℕ) + gap ≤ height →
    let depth := max fat (a * (M : ℕ) + gap)
    let faceWidth := projectedOutletWindowWidth M a K gap
    ∀ (C F : HalfOpenLatticeBox 2) (start : ℤ) (capHeight : ℕ) (upper : Bool),
      F.IsNestedIn C → depth ≤ capHeight →
      (∀ j, ((max fat faceWidth : ℕ) : ℤ) ≤ F.upper j - F.lower j) →
      let cap := tailPrismBox start capHeight C
      let receiver := tailPrismBox (if upper then start - (height : ℤ) else start + (capHeight : ℤ)) height C
      ∃ X : ExteriorReceiver P M a K gap cap,
        X.source = tailPrismBox start capHeight F ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = height ∧
        X.receivingBox = receiver ∧
        (∀ j : Fin 2, F.lower j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ F.upper j) ∧
        FiniteRegionTiling P (cap.finsetCells ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P cap.finsetCells := by
  obtain ⟨D, hD, select⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, ?_⟩
  intro M hM hD
  obtain ⟨minimum, hMin, select⟩ := select M hM hD
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM
  obtain ⟨K, fat, clear, hFat, hClear, select⟩ := select a ha haM 1
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight depth faceWidth C F start capHeight upper hFC hCap hWide cap receiver
  have hBox : ∀ j, (fat : ℤ) ≤ cap.upper j - cap.lower j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (fat : ℤ) ≤ start + (capHeight : ℤ) - start
      simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr ((le_max_left _ _).trans hCap))
    · change (fat : ℤ) ≤ C.upper k - C.lower k
      have hW := (Int.ofNat_le.mpr (le_max_left fat faceWidth)).trans (hWide k)
      have h := hFC k
      omega
  let A := ExteriorFatChart.singleBox fat cap hBox
  let S := tailPrismBox start capHeight F
  have hWin (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have h := (Int.ofNat_le.mpr (le_max_right fat faceWidth)).trans (hWide k)
    simpa only [faceWidth, projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  have hDepth : ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ S.upper 0 - S.lower 0 := by
    change _ ≤ start + (capHeight : ℤ) - start
    simpa only [add_sub_cancel_left] using (Int.ofNat_le.mpr ((le_max_right _ _).trans hCap))
  have hNest : cap.IsNestedIn cap := fun j => ⟨le_rfl,
    le_of_sub_nonneg ((Int.natCast_nonneg fat).trans (hBox j)), le_rfl⟩
  have hSource : S.IsNestedIn cap := by
    intro j
    refine Fin.cases ?_ (fun k => hFC k) j
    exact ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _), le_rfl⟩
  obtain ⟨X, hX, hAxis, hUpper, hH, hFrame, hTile, hCharge⟩ :=
    select gap height hGap hHeight cap A (0 : Fin 1) S 0 upper le_rfl (fun _ h => h) hNest hSource
      (by cases upper <;> rfl) hDepth hWin
  have hR : X.receivingBox = receiver := by
    change cap.farLayerBox X.axis X.reflected X.height = receiver
    rw [hAxis, hUpper, hH]
    apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun k => ?_) j
    · cases upper <;> simp [cap, receiver, tailPrismBox]
    · cases upper <;> simp [cap, receiver, tailPrismBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab]
    · cases upper <;> simp [cap, receiver, tailPrismBox]
    · cases upper <;> simp [cap, receiver, tailPrismBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab]
  exact ⟨X, hX, hAxis, hUpper, hH, hR, fun j => hFrame j.succ j.succ_ne_zero, hTile, hCharge⟩

end ContinuousRectangleTilings

end

/-! A four-cell chain keeps the literal cap-facing column, wall strip,
clipped turn strip and far landing room. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem capFourCellRelayChart_closedFace (fat : ℕ) (hFat : 0 < fat)
    (cell : Fin 4 → HalfOpenLatticeBox 3)
    (hWidth : ∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j)
    (hPair : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (h01 : FatRectangularFaceAdjacent fat (cell 0) (cell 1))
    (h12 : FatRectangularFaceAdjacent fat (cell 1) (cell 2))
    (h23 : FatRectangularFaceAdjacent fat (cell 2) (cell 3))
    (cap : HalfOpenLatticeBox 3) (upper : Bool)
    (hCap : ∀ j, cap.lower j < cap.upper j)
    (hAway : Disjoint (Finset.univ.biUnion fun v => (cell v).finsetCells) cap.finsetCells)
    (hLateral : ∀ j ≠ (0 : Fin 3), cap.lower j ≤ (cell 0).lower j ∧ (cell 0).upper j ≤ cap.upper j)
    (hFace : if upper then (cell 0).upper 0 = cap.lower 0 else (cell 0).lower 0 = cap.upper 0) :
    (capFourCellRelayChart fat cell hWidth hPair h01 h12 h23).closedFace (0 : Fin 4) 0 upper :=
  (capFourCellRelayChart fat cell hWidth hPair h01 h12 h23).closedFace_of_full_obstacle
    (Int.natCast_pos.mpr hFat) (0 : Fin 4) cap 0 upper hAway hCap hLateral hFace

end ContinuousRectangleTilings

end

/-! An actual early phase cap followed by the four literal relay cells. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_positiveInsetCapFourCellRelay_three_p2mProof_dea5d1420a6e {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth faceWidth oldHeight fat clear : ℕ,
      0 < depth ∧ 0 < faceWidth ∧ 0 < oldHeight ∧ 0 < fat ∧ 0 < clear ∧ (M : ℕ) ∣ oldHeight ∧
    ∀ buffer lateGap outputHeight : ℕ,
      clear ≤ buffer → clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    ∀ (C F : HalfOpenLatticeBox 2) (cut : ℤ) (capHeight : ℕ) (upper : Bool),
      F.IsNestedIn C → depth ≤ capHeight → (∀ j, (faceWidth : ℤ) ≤ F.upper j - F.lower j) →
    ∀ cell : Fin 4 → HalfOpenLatticeBox 3,
    let cap := inwardCapPrism cut capHeight (!upper) C
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    let tail := cell 3
    cell 0 = inwardCapPrism cut (oldHeight + buffer) upper F →
    (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    FatRectangularFaceAdjacent fat (cell 0) (cell 1) →
    FatRectangularFaceAdjacent fat (cell 1) (cell 2) →
    FatRectangularFaceAdjacent fat (cell 2) (cell 3) →
    Disjoint body cap.finsetCells →
    Disjoint cap.finsetCells (tail.farLayerBox 0 upper outputHeight).finsetCells →
    Disjoint body (tail.farLayerBox 0 upper outputHeight).finsetCells →
    ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ tail.upper 0 - tail.lower 0 →
    (∀ j ≠ (0 : Fin 3), (projectedOutletWindowWidth M a K lateGap : ℤ) ≤ tail.upper j - tail.lower j) →
    ∃ X : ExteriorReceiver P M a K lateGap tail,
      X.source = tail ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, tail.lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ tail.upper j.succ) ∧
      FiniteRegionTiling P ((cap.finsetCells ∪ body) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ body) := by
  obtain ⟨Dp, hDp, packet⟩ := hP.exists_insetPhaseCapPackets_three
  obtain ⟨Dr, _, relay⟩ := hP.exists_relayActualCapOutlet_three
  refine ⟨max Dp Dr, hDp.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨mp, hmp, packet⟩ := packet M hM ((le_max_left _ _).trans hD)
  obtain ⟨mr, _, relay⟩ := relay M hM ((le_max_right _ _).trans hD)
  refine ⟨max mp mr, hmp.trans_le (le_max_left _ _), ?_⟩
  intro a ha haM
  have hp : mp ≤ a := (le_max_left _ _).trans ha
  obtain ⟨oldK, oldFat, oldClear, hOldFat, _, packet⟩ := packet a hp haM
  obtain ⟨K, fat, clear, hFat, hClear, relay⟩ := relay a ((le_max_right _ _).trans ha) haM oldK
  let oldGap := max oldClear clear
  let oldDepth := a * (M : ℕ) + oldGap
  let oldHeight := oldDepth * (M : ℕ)
  let depth := max oldFat oldDepth
  let faceWidth := max oldFat (projectedOutletWindowWidth M a oldK oldGap)
  have hOldDepth : 0 < oldDepth := (Nat.mul_pos (hmp.trans_le hp) M.pos).trans_le (Nat.le_add_right _ _)
  have hOldHeight : oldDepth ≤ oldHeight := Nat.le_mul_of_pos_right _ M.pos
  refine ⟨K, depth, faceWidth, oldHeight, fat, clear, hOldDepth.trans_le (le_max_right _ _),
    hOldFat.trans_le (le_max_left _ _), hOldDepth.trans_le hOldHeight, hFat, hClear, dvd_mul_left _ _, ?_⟩
  intro buffer lateGap outputHeight hBuffer hLate hH C F cut capHeight upper hFC hCap hFW cell cap body tail
    hColumn hWidth hPair h01 h12 h23 hAway hCapFar hBodyFar hLateDepth hLateWidth
  let start := if upper then cut else cut - (capHeight : ℤ)
  have hStart : tailPrismBox start capHeight C = cap := by cases upper <;> rfl
  have hInput : ∃ oldX : ExteriorReceiver P M a oldK oldGap cap,
      oldX.axis = 0 ∧ oldX.reflected = upper ∧ oldX.height = oldHeight ∧
      (∀ j : Fin 2, F.lower j ≤ oldX.frame.frame.box.lower j.succ ∧ oldX.frame.frame.box.upper j.succ ≤ F.upper j) ∧
      FiniteRegionTiling P (cap.finsetCells ∪ oldX.output) := by
    rw [← hStart]
    obtain ⟨X, _, hAxis, hRef, hHeight, _, hFrame, hTile, _⟩ :=
      packet oldGap oldHeight (le_max_left _ _) hOldHeight C F start capHeight upper hFC hCap hFW
    exact ⟨X, hAxis, hRef, hHeight, hFrame, hTile⟩
  obtain ⟨oldX, hAxis, hRef, hOldX, hFrame, hTile⟩ := hInput
  have hPast : tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F =
      inwardCapPrism cut oldHeight upper F := by
    cases upper <;> simp [hRef, ExteriorReceiver.sourceCollarStart, cap, inwardCapPrism, tailPrismBox]
  have hColEq : (cell 0) = fixedReceiverBuffer
      (tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F) 0 upper buffer := by
    rw [hPast, inwardCapPrism_buffer, hColumn]
  have hPos (j : Fin 3) : cap.lower j < cap.upper j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · have h : (0 : ℤ) < capHeight := Int.natCast_pos.mpr (hOldDepth.trans_le ((le_max_right _ _).trans hCap))
      cases upper <;> simp [cap, inwardCapPrism, tailPrismBox] <;> omega
    · change C.lower k < C.upper k
      have h := hFC k
      have hw := hFW k
      have hf : (0 : ℤ) < faceWidth := Int.natCast_pos.mpr (hOldFat.trans_le (le_max_left _ _))
      omega
  have hLateral (j : Fin 3) (hj : j ≠ 0) :
      cap.lower j ≤ (cell 0).lower j ∧ (cell 0).upper j ≤ cap.upper j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    rw [hColumn]
    exact ⟨(hFC k).1, (hFC k).2.2⟩
  have hCapFace : if upper then (cell 0).upper 0 = cap.lower 0 else (cell 0).lower 0 = cap.upper 0 := by
    rw [hColumn]
    cases upper <;> simp [cap, inwardCapPrism, tailPrismBox]
  let A := capFourCellRelayChart fat cell hWidth hPair h01 h12 h23
  have hClosed := capFourCellRelayChart_closedFace fat hFat cell hWidth hPair h01 h12 h23 cap upper
    hPos hAway hLateral hCapFace
  exact relay oldGap lateGap outputHeight (le_max_right _ _) hLate hH oldX F oldHeight buffer upper
    hAxis hRef (hOldX ▸ hOldHeight) hOldX.le hBuffer hFrame A (0 : Fin 4) (3 : Fin 4) le_rfl
    (by change (0 : Fin 4) ≠ 3; decide) hColEq hClosed hAway.symm hCapFar hBodyFar hLateDepth hLateWidth hTile

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveInsetCapFourCellRelay_three_p2mProof_dea5d1420a6e := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveInsetCapFourCellRelay_three_p2mProof_dea5d1420a6e
