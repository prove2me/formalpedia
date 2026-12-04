-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_relayActualCapOutlet_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:52:36.133622+00:00
-- url     : https://prove2.me/submissions/78159903-8d25-40d9-8d16-7546bea7a3cb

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
import Definitions.hex_a7.hex_80.Def_RectangleTilingsFixedReceiverBuffer
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_08.hex_a7.Def_RectangleTilingsPhaseCapCellOutlet
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_e9.Def_RectangleTilingsFixedReceiverRecoding
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Theorems.hex_af.hex_fa.Thm_ContinuousRectangleTilings_ExteriorReceiver_exists_sourceCollarInventory
import Theorems.hex_5c.hex_4d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three

/-! The common projected exterior absorbs literal outgoing receiver fragments. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior



namespace ExteriorReceiver

variable {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}





theorem output_subset_receivingBox (X : ExteriorReceiver P M a K gap R) :
    X.output ⊆ X.receivingBox.finsetCells := Finset.inter_subset_left









end ExteriorReceiver



end ContinuousRectangleTilings

end

/-! A fixed inward buffer preserves the literal old cap outlet inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings



theorem fixedReceiverBuffer_contains (R : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer : ℕ) (hR : ∀ j, R.lower j ≤ R.upper j) :
    R.IsNestedIn (fixedReceiverBuffer R axis reflected buffer) := by
  intro j
  by_cases hj : j = axis
  · subst j
    cases reflected <;>
      simp only [fixedReceiverBuffer, Bool.false_eq_true, if_false, if_true,
        HalfOpenLatticeBox.axisSlab, Function.update_self] <;>
      exact ⟨by omega, hR axis, by omega⟩
  · cases reflected <;>
      simpa only [fixedReceiverBuffer, Bool.false_eq_true, if_false, if_true,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
        And.intro (le_refl (R.lower j)) ⟨hR j, le_refl (R.upper j)⟩

theorem fixedReceiverBuffer_keeps_cap_face (R : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer : ℕ) :
    (if reflected then (fixedReceiverBuffer R axis reflected buffer).upper axis = R.upper axis
      else (fixedReceiverBuffer R axis reflected buffer).lower axis = R.lower axis) ∧
      ∀ j ≠ axis, (fixedReceiverBuffer R axis reflected buffer).lower j = R.lower j ∧
        (fixedReceiverBuffer R axis reflected buffer).upper j = R.upper j := by
  constructor
  · cases reflected <;> simp [fixedReceiverBuffer, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    cases reflected <;> simp [fixedReceiverBuffer, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

/-- The small old cap receiver needs only its original fixed separation.
The fixed buffer opens the outgoing face; no late global gap is imposed
on any pair of unchanged old fragments. -/
theorem fixedReceiverBuffer_oldClear (R H : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer oldGap clear : ℕ)
    (hBuffer : clear ≤ buffer) (hGap : clear ≤ oldGap)
    (hNested : H.IsNestedIn R)
    (hOld : ∀ j,
      (H.lower j = R.lower j ∨ (oldGap : ℤ) ≤ H.lower j - R.lower j) ∧
      (H.upper j = R.upper j ∨ (oldGap : ℤ) ≤ R.upper j - H.upper j)) :
    H.IsNestedIn (fixedReceiverBuffer R axis reflected buffer) ∧
      FixedReceiverOldClear clear (fixedReceiverBuffer R axis reflected buffer) axis reflected H := by
  have hb := Int.ofNat_le.mpr hBuffer
  have hg := Int.ofNat_le.mpr hGap
  have hR (j) : R.lower j ≤ R.upper j := by have hh := hNested j; omega
  have hContain := fixedReceiverBuffer_contains R axis reflected buffer hR
  refine ⟨fun j => ⟨(hContain j).1.trans (hNested j).1, (hNested j).2.1,
    (hNested j).2.2.trans (hContain j).2.2⟩, ?_⟩
  intro j
  by_cases hj : j = axis
  · subst j
    have hn := hNested axis
    have ho := hOld axis
    cases reflected
    · simp only [fixedReceiverBuffer, Bool.false_eq_true, if_false, HalfOpenLatticeBox.axisSlab,
        Function.update_self]
      constructor
      · rcases ho.1 with he | hm
        · exact Or.inl ⟨he, Or.inr True.intro⟩
        · exact Or.inr (hg.trans hm)
      · exact Or.inr (by omega)
    · simp only [fixedReceiverBuffer, if_true, HalfOpenLatticeBox.axisSlab, Function.update_self]
      constructor
      · exact Or.inr (by omega)
      · rcases ho.2 with he | hm
        · exact Or.inl ⟨he, Or.inr True.intro⟩
        · exact Or.inr (hg.trans hm)
  · have hEnds := (fixedReceiverBuffer_keeps_cap_face R axis reflected buffer).2 j hj
    rw [hEnds.1, hEnds.2]
    constructor
    · rcases (hOld j).1 with he | hm
      · exact Or.inl ⟨he, Or.inl hj⟩
      · exact Or.inr (hg.trans hm)
    · rcases (hOld j).2 with he | hm
      · exact Or.inl ⟨he, Or.inl hj⟩
      · exact Or.inr (hg.trans hm)





end ContinuousRectangleTilings

end

/-! Preserve the original positive cap outlet while adjoining its positive recoder. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.join_receiver_recoding {d : ℕ} {P : Finset (Box d)}
    (cap body holes output : Finset (Site d)) (hHoles : holes ⊆ body)
    (hCapBody : Disjoint cap body) (hCapOutput : Disjoint cap output) (hBodyOutput : Disjoint body output)
    (hPrefix : FiniteRegionTiling P (cap ∪ holes))
    (hRecoder : FiniteRegionTiling P ((body \ holes) ∪ output)) :
    FiniteRegionTiling P ((cap ∪ body) ∪ output) := by
  classical
  have hApart : Disjoint (cap ∪ holes) ((body \ holes) ∪ output) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rcases Finset.mem_union.mp hu with hc | hh <;> rcases Finset.mem_union.mp hv with hb | ho
    · exact Finset.disjoint_left.mp hCapBody hc (Finset.mem_sdiff.mp hb).1
    · exact Finset.disjoint_left.mp hCapOutput hc ho
    · exact (Finset.mem_sdiff.mp hb).2 hh
    · exact Finset.disjoint_left.mp hBodyOutput (hHoles hh) ho
  have hExact : (cap ∪ holes) ∪ ((body \ holes) ∪ output) = (cap ∪ body) ∪ output := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · rcases Finset.mem_union.mp hu with hc | hh
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hHoles hh))
      · rcases Finset.mem_union.mp hu with hb | ho
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1)
        · exact Finset.mem_union_right _ ho
    · intro hu
      rcases Finset.mem_union.mp hu with hu | ho
      · rcases Finset.mem_union.mp hu with hc | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
        · by_cases hh : u ∈ holes
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hh⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ho)
  exact hExact ▸ hPrefix.union hRecoder hApart







end ContinuousRectangleTilings

end

/-! Preserve an actual early cap outlet while routing through a four-cell
relay. Only the final cell needs the late outgoing width and gap. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_relayActualCapOutlet_three_p2mProof_1aae69b075c1 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldK : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ earlyGap lateGap lateHeight : ℕ,
      clear ≤ earlyGap → clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ lateHeight →
    ∀ {cap : HalfOpenLatticeBox 3}
      (oldX : ExteriorReceiver P M a oldK earlyGap cap) (F : HalfOpenLatticeBox 2)
      (oldHeight buffer : ℕ) (upper : Bool),
      oldX.axis = 0 → oldX.reflected = upper → a * (M : ℕ) + earlyGap ≤ oldX.height →
      oldX.height ≤ oldHeight → clear ≤ buffer →
      (∀ j : Fin 2, F.lower j ≤ oldX.frame.frame.box.lower j.succ ∧
        oldX.frame.frame.box.upper j.succ ≤ F.upper j) →
    let receiver := tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F
    let early := fixedReceiverBuffer receiver 0 upper buffer
    ∀ {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (head tail : Fin A.count),
      A.count ≤ 4 → head ≠ tail → A.cell head = early → A.closedFace head 0 upper →
      Disjoint cap.finsetCells U →
      Disjoint cap.finsetCells ((A.cell tail).farLayerBox 0 upper lateHeight).finsetCells →
      Disjoint U ((A.cell tail).farLayerBox 0 upper lateHeight).finsetCells →
      ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ (A.cell tail).upper 0 - (A.cell tail).lower 0 →
      (∀ j ≠ (0 : Fin 3), (projectedOutletWindowWidth M a K lateGap : ℤ) ≤
        (A.cell tail).upper j - (A.cell tail).lower j) →
      FiniteRegionTiling P (cap.finsetCells ∪ oldX.output) →
      ∃ X : ExteriorReceiver P M a K lateGap (A.cell tail),
        X.source = A.cell tail ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = lateHeight ∧
        (∀ j : Fin 2, (A.cell tail).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ (A.cell tail).upper j.succ) ∧
        FiniteRegionTiling P ((cap.finsetCells ∪ U) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ U) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three
  refine ⟨D, hD, ?_⟩
  intro M hM hD
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hD
  refine ⟨minimum, hMin, ?_⟩
  intro a ha haM oldK
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a ha haM 4 oldK (2 * (a * M))
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro earlyGap lateGap lateHeight hEarly hLate hLateHeight cap oldX F oldHeight buffer upper
    hAxis hRef hDepth hH hBuffer hFrame receiver early U A head tail
    hCount hDistinct hHead hClosed hCapBody hCapFar hBodyFar hDepthTail hWidth hCap
  let host := A.cell tail
  obtain ⟨H, hLiteral, hNest, hWidths, hLower, hUpper, hLateral, hApart⟩ :=
    oldX.exists_sourceCollarInventory (hMin.trans_le ha) hAxis hDepth oldHeight earlyGap hH le_rfl F hFrame
  have hBoundary (p : Fin oldX.packet.count) (j : Fin 3) :
      ((H p).lower j = receiver.lower j ∨ (earlyGap : ℤ) ≤ (H p).lower j - receiver.lower j) ∧
      ((H p).upper j = receiver.upper j ∨ (earlyGap : ℤ) ≤ receiver.upper j - (H p).upper j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨hLower p, hUpper p⟩
    · exact ⟨Or.inr (hLateral p k).1, Or.inr (hLateral p k).2⟩
  have hWide (p : Fin oldX.packet.count) (j : Fin 3) :
      (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ ((2 * (a * M) : ℕ) : ℤ) :=
    ⟨(Int.ofNat_le.mpr ha).trans (hWidths p j).1, (hWidths p j).2⟩
  have hBuffered (p : Fin oldX.packet.count) :=
    fixedReceiverBuffer_oldClear receiver (H p) 0 upper buffer earlyGap clear
      hBuffer hEarly (hNest p) (hBoundary p)
  have hNestHead (p : Fin oldX.packet.count) : (H p).IsNestedIn (A.cell head) := hHead.symm ▸ (hBuffered p).1
  have hLocal (p : Fin oldX.packet.count) : A.HoleClear clear head (H p) := by
    intro j
    rw [hHead]
    by_cases hj : j = 0
    · subst j
      obtain ⟨hl, hu⟩ := (hBuffered p).2 0
      refine ⟨hl.imp_left ?_, hu.imp_left ?_⟩
      · rintro ⟨he, h | h⟩
        · exact (h rfl).elim
        · exact ⟨he, h ▸ hClosed⟩
      · rintro ⟨he, h | h⟩
        · exact (h rfl).elim
        · exact ⟨he, h ▸ hClosed⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      obtain ⟨hl, hu⟩ := hLateral p k
      obtain ⟨heL, heU⟩ := (fixedReceiverBuffer_keeps_cap_face receiver 0 upper buffer).2 k.succ
        k.succ_ne_zero
      exact ⟨Or.inr (heL.symm ▸ (Int.ofNat_le.mpr hEarly).trans hl),
        Or.inr (heU.symm ▸ (Int.ofNat_le.mpr hEarly).trans hu)⟩
  have hSep : Pairwise fun p q => (H p).SeparatedBy (H q) (clear : ℤ) := by
    intro p q hn
    obtain ⟨j, h⟩ := hApart hn
    have hG : (clear : ℤ) ≤ earlyGap := Int.ofNat_le.mpr hEarly
    exact ⟨j, h.imp (fun hh => by omega) (fun hh => by omega)⟩
  have hSelf : (A.cell tail).IsNestedIn (A.cell tail) := fun j => ⟨le_rfl,
    sub_nonneg.mp ((Int.natCast_nonneg fat).trans (A.width tail j)), le_rfl⟩
  obtain ⟨X, hSource, hXaxis, hXref, hHX, hXframe, hTile, hCharge⟩ :=
    fill lateGap lateHeight hLate hLateHeight host A head tail oldX.packet.count H (A.cell tail) 0 upper
      hDistinct oldX.packet.count_le hCount hBodyFar hNestHead hWide hLocal hSep hSelf hSelf
      (by cases upper <;> rfl) hDepthTail
      (fun j hj => by simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hWidth j hj)
  rw [hLiteral] at hTile hCharge
  have hOldInside : oldX.output ⊆ U := by
    rw [← hLiteral]
    intro u hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact A.cell_subset head ((hNestHead p).finsetCells_subset hu)
  have hXfar : X.output ⊆ (host.farLayerBox 0 upper lateHeight).finsetCells := by
    have ht := X.output_subset_receivingBox
    simpa only [ExteriorReceiver.receivingBox, hXaxis, hXref, hHX] using ht
  have hXCap := hCapFar.mono_right hXfar
  have hXBody := hBodyFar.mono_right hXfar
  have hWhole := FiniteRegionTiling.join_receiver_recoding cap.finsetCells U oldX.output X.output
    hOldInside hCapBody hXCap hXBody hCap hTile
  refine ⟨X, hSource, hXaxis, hXref, hHX, fun j => hXframe j.succ j.succ_ne_zero, hWhole, ?_⟩
  have hAll := hWhole.charge_eq_zero
  rw [finiteRegionCharge_union _ _ _ (Finset.disjoint_union_left.mpr ⟨hXCap, hXBody⟩)] at hAll
  exact eq_neg_of_add_eq_zero_right hAll

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_relayActualCapOutlet_three_p2mProof_1aae69b075c1 := @ContinuousRectangleTilings.TwoAxisCondition.exists_relayActualCapOutlet_three_p2mProof_1aae69b075c1
