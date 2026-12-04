-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveMarkedReceiverFamilies_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:19:23.183479+00:00
-- url     : https://prove2.me/submissions/1c5b7ded-4705-4573-b38c-420e317e02ba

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_60.hex_52.Thm_ContinuousRectangleTilings_DirectedFacePacket_exists_closedFaceWindowInventory
import Theorems.hex_1c.hex_b6.Thm_ContinuousRectangleTilings_ExteriorFatChart_closedFace_of_full_obstacle

/-! Install several literal old fragments in each marked native chart cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each native receiver owns one full marked cell and a bounded finite
family of old boxes. Empty cells receive the genuinely empty inventory.
The installed global inventory has exactly the original physical union. -/
theorem ExteriorFatChart.install_markedHoleFamilies {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
    (mark : κ → Fin A.count) (hInj : Function.Injective mark)
    (nativeCount : κ → ℕ) (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3)
    (oldCount minimum oldBound clearance : ℕ)
    (hCount : ∀ i, nativeCount i ≤ oldCount)
    (hNest : ∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i)))
    (hWidth : ∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
      (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ))
    (hClear : ∀ i p, A.HoleClear clearance (mark i) (nativeHole i p))
    (hSep : ∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) :
    ∃ (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      (∀ v, n v ≤ oldCount) ∧
      (∀ v p, (H v p).IsNestedIn (A.cell v)) ∧
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ v p, A.HoleClear clearance v (H v p)) ∧
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) ∧
      (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (H v p).finsetCells) =
        Finset.univ.biUnion (fun i => Finset.univ.biUnion fun p => (nativeHole i p).finsetCells) := by
  classical
  let family (i : κ) := Finset.univ.biUnion fun p => (nativeHole i p).finsetCells
  let regionAt (v : Fin A.count) := (Finset.univ.filter fun i => mark i = v).biUnion family
  have perCell (v : Fin A.count) : ∃ (n : ℕ) (H : Fin n → HalfOpenLatticeBox 3),
      n ≤ oldCount ∧ (Finset.univ.biUnion fun p => (H p).finsetCells) = regionAt v ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (H p)) ∧
      Pairwise (fun p q => (H p).SeparatedBy (H q) (clearance : ℤ)) := by
    by_cases h : ∃ i, mark i = v
    · obtain ⟨i, rfl⟩ := h
      have hs : (Finset.univ.filter fun k => mark k = mark i) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact hInj.eq_iff
      refine ⟨nativeCount i, nativeHole i, hCount i, ?_, hNest i, hWidth i, hClear i, hSep i⟩
      dsimp [regionAt]
      rw [hs, Finset.singleton_biUnion]
    · have hs : (Finset.univ.filter fun i => mark i = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h ⟨i, (Finset.mem_filter.mp hi).2⟩
      refine ⟨0, Fin.elim0, Nat.zero_le _, ?_, fun p => Fin.elim0 p,
        fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      dsimp [regionAt]
      rw [hs, Finset.biUnion_empty]
      simp
  choose n H hN hLiteral hNesting hThickness hClearance hSeparate using perCell
  refine ⟨n, H, hN, hNesting, hThickness, hClearance, hSeparate, ?_⟩
  ext x
  simp only [hLiteral, regionAt, family, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, i, _, p, hx⟩ => ⟨i, p, hx⟩,
    fun ⟨i, p, hx⟩ => ⟨mark i, i, rfl, p, hx⟩⟩

/-- Positive central bulk around many bounded old fragments per native
receiver. The common protected face is represented by the checked
`HoleClear` predicate, so it may be an internal cap/finger interface. -/
theorem TwoAxisCondition.exists_positiveMarkedFaceHoleFamilies_three_periodBound
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
      ∀ N oldCount oldBound : ℕ, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
        (mark : κ → Fin A.count) (nativeCount : κ → ℕ)
        (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N → (∀ i, nativeCount i ≤ oldCount) →
      (∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i))) →
      (∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
        (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, A.HoleClear clearance (mark i) (nativeHole i p)) →
      (∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) := by
  obtain ⟨D, hD, hFill⟩ := hP.exists_positiveExteriorFatChart_faceHoles_three_periodBound
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hMinimumPeriod, hFill⟩ := hFill M hM hDM
  refine ⟨minimum, hMin, hMinimumPeriod, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, hFill⟩ := hFill N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro region A κ inst mark nativeCount nativeHole hInj hN hCount hNest hWidth hHoleClear hSep hZero
  obtain ⟨n, H, hN', hNest', hWidth', hClear', hSep', hExact⟩ := A.install_markedHoleFamilies
    mark hInj nativeCount nativeHole oldCount minimum oldBound clearance hCount hNest hWidth hHoleClear hSep
  have hResult := hFill A n H hN hN' hNest' hWidth' hClear' hSep'
  dsimp only at hResult
  rw [hExact] at hResult
  exact hResult hZero

theorem TwoAxisCondition.exists_positiveMarkedFaceHoleFamilies_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ N oldCount oldBound : ℕ, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
        (mark : κ → Fin A.count) (nativeCount : κ → ℕ)
        (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N → (∀ i, nativeCount i ≤ oldCount) →
      (∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i))) →
      (∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
        (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, A.HoleClear clearance (mark i) (nativeHole i p)) →
      (∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) :=
  (hP.exists_positiveMarkedFaceHoleFamilies_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings

end

/-! Read native outgoing packets in a chosen partial coarse window. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ExteriorReceiver

/-- The outgoing packet is unchanged. Only its actual frame must fit
in the coarse receiver cell; that cell may cover a strict subrectangle
of the native room's far face. -/
theorem exists_windowFragments {P : Finset (Box 3)} {M a K gap : ℕ}
    {R : HalfOpenLatticeBox 3} (X : ExteriorReceiver P M a K gap R) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (hFat : 0 < fat) (v : Fin A.count)
    (hOmit : Disjoint region R.finsetCells) (hR : ∀ j, R.lower j < R.upper j)
    (hNormal : (A.cell v).lower X.axis ≤ X.receivingBox.lower X.axis ∧
      X.receivingBox.upper X.axis ≤ (A.cell v).upper X.axis)
    (hTangent : ∀ j ≠ X.axis, (A.cell v).lower j ≤ X.frame.frame.box.lower j ∧
      X.frame.frame.box.upper j ≤ (A.cell v).upper j)
    (hCover : ∀ j ≠ X.axis, R.lower j ≤ (A.cell v).lower j ∧ (A.cell v).upper j ≤ R.upper j)
    (hShared : if X.reflected then (A.cell v).upper X.axis = R.lower X.axis
      else (A.cell v).lower X.axis = R.upper X.axis)
    {clear : ℕ} (hClear : clear ≤ gap) :
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  have hA := X.frame_axis
  have hF := X.frame_level
  have hl := R.farLayerBox_normal_lower X.axis X.reflected X.height
  have hu := R.farLayerBox_normal_upper X.axis X.reflected X.height
  change X.receivingBox.lower X.axis = _ at hl
  change X.receivingBox.upper X.axis = _ at hu
  have hHeight : (0 : ℤ) < (X.height : ℤ) := Int.natCast_pos.mpr X.height_pos
  have hPos : X.receivingBox.lower X.axis < X.receivingBox.upper X.axis := by
    cases h : X.reflected <;> simp [h] at hl hu <;> omega
  have hClosed := A.closedFace_of_full_obstacle hFat v R X.axis X.reflected hOmit hR hCover hShared
  refine X.packet.exists_closedFaceWindowInventory X.frame ha A v X.reflected hClear
    ?_ ?_ ?_ ?_ (hA.symm ▸ hClosed) ?_
  · change (A.cell v).lower X.frame.frame.axis ≤ X.receivingBox.lower X.frame.frame.axis ∧
      X.receivingBox.upper X.frame.frame.axis ≤ (A.cell v).upper X.frame.frame.axis
    rwa [hA]
  · intro j hj
    exact hTangent j (hA ▸ hj)
  · change X.frame.frame.level = if X.reflected then X.receivingBox.upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis
    rw [hA]
    by_cases h : X.reflected = true
    · simp only [if_pos h] at hu hF ⊢
      exact hF.trans hu.symm
    · simp only [if_neg h] at hl hF ⊢
      exact hF.trans hl.symm
  · change if X.reflected then X.receivingBox.upper X.frame.frame.axis = (A.cell v).upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis = (A.cell v).lower X.frame.frame.axis
    rw [hA]
    by_cases h : X.reflected = true
    · simp only [if_pos h] at hu hShared ⊢
      exact hu.trans hShared.symm
    · simp only [if_neg h] at hl hShared ⊢
      exact hl.trans hShared.symm
  · change X.receivingBox.lower X.frame.frame.axis < X.receivingBox.upper X.frame.frame.axis
    rwa [hA]

end ContinuousRectangleTilings.ExteriorReceiver

end

/-! Actual frame geometry separates fragments from different unchanged packets. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.subbox_frame_clearance
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V} (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap)
    (H : HalfOpenLatticeBox 3) (hPos : ∀ j, H.lower j < H.upper j)
    (hSub : H.finsetCells ⊆ packet.region) :
    ∀ j, W.frame.box.lower j + (gap : ℤ) ≤ H.lower j ∧
      H.upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos (hSub.trans packet.inside)
  intro j
  have hh := W.frame.trim_clearance (a * M) gap le_rfl j
  have he := hb j
  change W.frame.box.lower j + (gap : ℤ) ≤ ((W.trim (a * M) gap le_rfl).frame.box).lower j ∧
    ((W.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ W.frame.box.upper j at hh
  omega

theorem ExteriorReceiver.output_subset_frame {P : Finset (Box 3)} {M a K gap : ℕ}
    {R : HalfOpenLatticeBox 3} (X : ExteriorReceiver P M a K gap R) :
    X.output ⊆ X.frame.frame.box.finsetCells := by
  intro x hx
  have hp := X.packet.inside (Finset.mem_inter.mp hx).2
  apply (X.frame.frame.box.mem_finsetCells_iff _).mpr
  intro j
  have hh := X.frame.frame.trim_clearance (a * M) gap le_rfl j
  change X.frame.frame.box.lower j + (gap : ℤ) ≤ ((X.frame.trim (a * M) gap le_rfl).frame.box).lower j ∧
    ((X.frame.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ X.frame.frame.box.upper j at hh
  have he := (((X.frame.trim (a * M) gap le_rfl).frame.box).mem_finsetCells_iff _).mp hp j
  have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings

end

/-! Merge several literal packet inventories in one protected receiver cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Several incoming cap/finger packet inventories may share one marked
native cell. The actual boxes are only reindexed; their physical union,
clearance and cross-packet separation are retained exactly. -/
theorem ExteriorFatChart.merge_receiverInventories {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (v : Fin A.count) {ι : Type} (I : Finset ι)
    (count : ι → ℕ) (box : ∀ i, Fin (count i) → HalfOpenLatticeBox 3)
    (K minimum bound clearance : ℕ)
    (hCount : ∀ i ∈ I, count i ≤ K)
    (hNest : ∀ i ∈ I, ∀ p, (box i p).IsNestedIn (A.cell v))
    (hWidth : ∀ i ∈ I, ∀ p j, (minimum : ℤ) ≤ (box i p).upper j - (box i p).lower j ∧
      (box i p).upper j - (box i p).lower j ≤ (bound : ℤ))
    (hClear : ∀ i ∈ I, ∀ p, A.HoleClear clearance v (box i p))
    (hSame : ∀ i ∈ I, Pairwise fun p q => (box i p).SeparatedBy (box i q) (clearance : ℤ))
    (hCross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ p q, (box i p).SeparatedBy (box j q) (clearance : ℤ)) :
    ∃ (n : ℕ) (H : Fin n → HalfOpenLatticeBox 3),
      n ≤ I.card * K ∧
      (Finset.univ.biUnion fun p => (H p).finsetCells) =
        I.biUnion (fun i => Finset.univ.biUnion fun p => (box i p).finsetCells) ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (bound : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (H p)) ∧
      Pairwise (fun p q => (H p).SeparatedBy (H q) (clearance : ℤ)) := by
  classical
  let Ξ := Σ i : ↥I, Fin (count i.val)
  let n := Fintype.card Ξ
  let e : Fin n ≃ Ξ := (Fintype.equivFin Ξ).symm
  let H (p : Fin n) := box (e p).1.val (e p).2
  have hCard : n = ∑ i : ↥I, count i.val := by simp only [n, Ξ, Fintype.card_sigma, Fintype.card_fin]
  have hN : n ≤ I.card * K := by
    rw [hCard]
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ↥I)) => hCount i.val i.property)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] using hh
  refine ⟨n, H, hN, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(e p).1.val, (e p).1.property, (e p).2, hp⟩
    · rintro ⟨i, hi, p, hp⟩
      refine ⟨e.symm ⟨⟨i, hi⟩, p⟩, ?_⟩
      have he := e.apply_symm_apply (⟨⟨i, hi⟩, p⟩ : Ξ)
      change x ∈ (box (e (e.symm (⟨⟨i, hi⟩, p⟩ : Ξ))).1.val (e (e.symm (⟨⟨i, hi⟩, p⟩ : Ξ))).2).finsetCells
      rw [he]
      exact hp
  · intro p
    exact hNest (e p).1.val (e p).1.property (e p).2
  · intro p j
    exact hWidth (e p).1.val (e p).1.property (e p).2 j
  · intro p
    exact hClear (e p).1.val (e p).1.property (e p).2
  · intro p q hpq
    generalize heP : e p = ep
    generalize heQ : e q = eq
    obtain ⟨i, pi⟩ := ep
    obtain ⟨j, pj⟩ := eq
    by_cases hij : i = j
    · subst j
      have hpi : pi ≠ pj := by
        intro he
        apply hpq
        apply e.injective
        rw [heP, heQ]
        exact congrArg (fun x => (⟨i, x⟩ : Ξ)) he
      change (box (e p).1.val (e p).2).SeparatedBy (box (e q).1.val (e q).2) _
      rw [heP, heQ]
      exact hSame i.val i.property hpi
    · change (box (e p).1.val (e p).2).SeparatedBy (box (e q).1.val (e q).2) _
      rw [heP, heQ]
      exact hCross i.val i.property j.val j.property (fun he => hij (Subtype.ext he)) pi pj

end ContinuousRectangleTilings

end

/-! Several unchanged native packets in a common actual marked receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Mixed endpoint charts can use several packets in the same marked
cell. Separation is checked on the actual full source/target frames. -/
theorem TwoAxisCondition.exists_positiveMarkedReceiverFamilies_three_p2mProof_8b4b42df498a {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N packetBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap : ℕ, clearance ≤ gap →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region),
        A.count ≤ N →
      ∀ {κ : Type} [Fintype κ] (R : κ → HalfOpenLatticeBox 3)
        (X : ∀ i, ExteriorReceiver P M a K gap (R i)) (mark : κ → Fin A.count),
      Fintype.card κ ≤ packetBound → (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, (A.cell (mark i)).lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ (A.cell (mark i)).upper (X i).axis) →
      (∀ i j, j ≠ (X i).axis → (A.cell (mark i)).lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ (A.cell (mark i)).upper j) →
      (∀ i j, j ≠ (X i).axis → (R i).lower j ≤ (A.cell (mark i)).lower j ∧
        (A.cell (mark i)).upper j ≤ (R i).upper j) →
      (∀ i, if (X i).reflected then (A.cell (mark i)).upper (X i).axis = (R i).lower (X i).axis
        else (A.cell (mark i)).lower (X i).axis = (R i).upper (X i).axis) →
      (∀ i k, i ≠ k → mark i = mark k →
        (X i).frame.frame.box.SeparatedBy (X k).frame.frame.box 0) →
      let outputs := Finset.univ.biUnion fun i => (X i).output
      outputs ⊆ region ∧ (Pairwise fun i k => Disjoint (X i).output (X k).output) ∧
        (finiteRegionCharge P (region \ outputs) = 0 → FiniteRegionTiling P (region \ outputs)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N packetBound hMinA => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill N (packetBound * K) (2 * (a * M))
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap region A hN κ _ R X mark hCard
    hOmit hR hNormal hTangent hCover hShared hFramePair outputs
  have ha : 0 < a := hMin.trans_le hMinA
  choose H hLiteral hNest hWidth hHoleClear hSep using fun i =>
    (X i).exists_windowFragments ha A (Int.natCast_pos.mpr hFat) (mark i) (hOmit i) (hR i)
      (hNormal i) (hTangent i) (hCover i) (hShared i) hGap
  have hFrameBounds (i : κ) (p : Fin (X i).packet.count) :=
    (X i).packet.subbox_frame_clearance (X i).frame (H i p)
      (fun j => by have hh := (hWidth i p j).1; have hp := Int.natCast_pos.mpr ha; omega)
      (fun x hx => (Finset.mem_inter.mp ((hLiteral i) ▸
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)).2)
  have hCross (i k : κ) (hik : i ≠ k) (he : mark i = mark k)
      (p : Fin (X i).packet.count) (q : Fin (X k).packet.count) :
      (H i p).SeparatedBy (H k q) (clearance : ℤ) := by
    obtain ⟨j, hs | hs⟩ := hFramePair i k hik he
    all_goals
      have hi := hFrameBounds i p j
      have hk := hFrameBounds k q j
      have hc : (clearance : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
      have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩
  let labels (v : Fin A.count) := (Finset.univ : Finset κ).filter fun i => mark i = v
  have perCell (v : Fin A.count) : ∃ (n : ℕ) (B : Fin n → HalfOpenLatticeBox 3),
      n ≤ packetBound * K ∧
      (Finset.univ.biUnion fun p => (B p).finsetCells) = (labels v).biUnion (fun i => (X i).output) ∧
      (∀ p, (B p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (B p).upper j - (B p).lower j ∧
        (B p).upper j - (B p).lower j ≤ ((2 * (a * M) : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (B p)) ∧
      Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) := by
    have hLabel (i : κ) (hi : i ∈ labels v) : mark i = v := (Finset.mem_filter.mp hi).2
    have hCountLabel : (labels v).card ≤ packetBound := by
      have hh := Finset.card_le_card (Finset.filter_subset (fun i => mark i = v) (Finset.univ : Finset κ))
      exact (by simpa only [Finset.card_univ] using hh : (labels v).card ≤ Fintype.card κ).trans hCard
    obtain ⟨n, B, hn, hLit, hNested, hWidths, hClearance, hSeparate⟩ :=
      A.merge_receiverInventories v (labels v) (fun i => (X i).packet.count) H K a (2 * (a * M)) clearance
        (fun i _ => (X i).packet.count_le)
        (fun i hi => by rw [← hLabel i hi]; exact hNest i)
        (fun i _ p j => ⟨(hWidth i p j).1, by simpa only [Nat.cast_mul] using (hWidth i p j).2⟩)
        (fun i hi => by rw [← hLabel i hi]; exact hHoleClear i)
        (fun i _ => hSep i)
        (fun i hi k hk hik => hCross i k hik ((hLabel i hi).trans (hLabel k hk).symm))
    refine ⟨n, B, hn.trans (Nat.mul_le_mul_right K hCountLabel), ?_, hNested, hWidths, hClearance, hSeparate⟩
    exact hLit.trans (Finset.biUnion_congr rfl (fun i _ => hLiteral i))
  choose n B hn hLit hNested hWidths hClearance hSeparate using perCell
  have hOutSub : outputs ⊆ region := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    rw [← hLiteral i] at hi
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hi
    exact A.cell_subset (mark i) ((hNest i p).finsetCells_subset hp)
  have hOutPair : Pairwise fun i k => Disjoint (X i).output (X k).output := by
    intro i k hik
    by_cases he : mark i = mark k
    · exact ((hFramePair i k hik he).disjoint_finsetCells (by norm_num)).mono
        (X i).output_subset_frame (X k).output_subset_frame
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      rw [← hLiteral i] at hx
      rw [← hLiteral k] at hy
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hy
      exact Set.disjoint_left.mp (A.disjoint he)
        (((A.cell (mark i)).mem_finsetCells_iff x).mp ((hNest i p).finsetCells_subset hp))
        (((A.cell (mark k)).mem_finsetCells_iff x).mp ((hNest k q).finsetCells_subset hq))
  refine ⟨hOutSub, hOutPair, ?_⟩
  have hExact : (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (B v p).finsetCells) = outputs := by
    ext x
    simp only [hLit, labels, outputs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, i, _, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨mark i, i, rfl, hx⟩⟩
  have hFinish := fill A id n B Function.injective_id hN hn hNested
    (fun v p j => ⟨(Int.ofNat_le.mpr hMinA).trans (hWidths v p j).1, (hWidths v p j).2⟩)
    hClearance hSeparate
  rw [hExact] at hFinish
  exact hFinish

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveMarkedReceiverFamilies_three_p2mProof_8b4b42df498a := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveMarkedReceiverFamilies_three_p2mProof_8b4b42df498a
