-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveNativeBranchBulk_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:10:50.566088+00:00
-- url     : https://prove2.me/submissions/c14ed0cc-bc9e-47c3-8206-8d9bc42d7868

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
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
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

/-! Close the late auxiliary bulk around actual native branch packets and the array slots. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each early native branch delivers its actual packet to a designated
regular chart cell. Array holes occupy separate designated cells. The
late fill uses the combined exact hole inventory in these same cells. -/
theorem TwoAxisCondition.exists_positiveNativeBranchBulk_three_p2mProof_a0b4ad7b98ac
    {H : Finset (Box 3)} (hH : TwoAxisCondition H) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N arrayCount arrayBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ,
      0 < fat ∧ 0 < clearance ∧ ∀ gap : ℕ, clearance ≤ gap →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (R : κ → HalfOpenLatticeBox 3) (X : ∀ i, ExteriorReceiver H M a K gap (R i))
        (mark : κ ⊕ τ → Fin A.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        B.lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
          (X i).receivingBox.upper (X i).axis ≤ B.upper (X i).axis) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ (X i).axis, B.lower j ≤ (X i).frame.frame.box.lower j ∧
          (X i).frame.frame.box.upper j ≤ B.upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ (X i).axis, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        if (X i).reflected then B.upper (X i).axis = (R i).lower (X i).axis
        else B.lower (X i).axis = (R i).upper (X i).axis) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p, (old t p).IsNestedIn (A.cell (mark (.inr t)))) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p, A.HoleClear clearance (mark (.inr t)) (old t p)) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (clearance : ℤ)) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let packets := Finset.univ.biUnion fun i => (X i).output
      (∀ i, (X i).output ⊆ region \ arrays) ∧
      (Pairwise fun i j => Disjoint (X i).output (X j).output) ∧
      (finiteRegionCharge H ((region \ arrays) \ packets) = 0 →
        FiniteRegionTiling H ((region \ arrays) \ packets)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hH.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N arrayCount arrayBound hMinA => ?_⟩
  let maxCount := max K arrayCount
  let maxBound := max (2 * (a * M)) arrayBound
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill N maxCount maxBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap hGap region A κ τ _ _ R X mark count old hMark hN hOmit hPos hNormal hFrame hCover hFace
    hOldCount hOldNest hOldW hOldClear hOldSep arrays packets
  have ha : 0 < a := hMin.trans_le hMinA
  choose fragments hLiteral hNested hWidth hClearance hSeparate using
    fun i => (X i).exists_windowFragments ha A (Int.natCast_pos.mpr hFat) (mark (.inl i))
      (hOmit i) (hPos i) (hNormal i) (hFrame i) (hCover i) (hFace i) hGap
  let n : κ ⊕ τ → ℕ := Sum.elim (fun i => (X i).packet.count) count
  let hole : ∀ t : κ ⊕ τ, Fin (n t) → HalfOpenLatticeBox 3 := fun t => Sum.casesOn t fragments old
  have hCount (t : κ ⊕ τ) : n t ≤ maxCount := by
    cases t with
    | inl i => exact (X i).packet.count_le.trans (le_max_left _ _)
    | inr i => exact (hOldCount i).trans (le_max_right _ _)
  have hNest (t : κ ⊕ τ) (p : Fin (n t)) : (hole t p).IsNestedIn (A.cell (mark t)) := by
    cases t with
    | inl i => exact hNested i p
    | inr i => exact hOldNest i p
  have hW (t : κ ⊕ τ) (p : Fin (n t)) (j : Fin 3) :
      (minimum : ℤ) ≤ (hole t p).upper j - (hole t p).lower j ∧
        (hole t p).upper j - (hole t p).lower j ≤ (maxBound : ℤ) := by
    cases t with
    | inl i =>
      have h := hWidth i p j
      exact ⟨(Int.ofNat_le.mpr hMinA).trans h.1,
        h.2.trans (by exact_mod_cast (le_max_left (2 * (a * (M : ℕ))) arrayBound))⟩
    | inr i =>
      have h := hOldW i p j
      exact ⟨h.1, h.2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
  have hHC (t : κ ⊕ τ) (p : Fin (n t)) : A.HoleClear clearance (mark t) (hole t p) := by
    cases t with
    | inl i => exact hClearance i p
    | inr i => exact hOldClear i p
  have hSep (t : κ ⊕ τ) : Pairwise fun p q => (hole t p).SeparatedBy (hole t q) (clearance : ℤ) := by
    cases t with
    | inl i => exact hSeparate i
    | inr i => exact hOldSep i
  have hExact : (Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (hole t p).finsetCells) =
      arrays ∪ packets := by
    ext x
    simp only [arrays, packets, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨(i | t), p, hp⟩
      · exact Or.inr ⟨i, (hLiteral i) ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩⟩
      · exact Or.inl ⟨t, p, hp⟩
    · rintro (⟨t, p, hp⟩ | ⟨i, hi⟩)
      · exact ⟨.inr t, p, hp⟩
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((hLiteral i).symm ▸ hi)
        exact ⟨.inl i, p, hp⟩
  have hOut (i : κ) : (X i).output ⊆ (A.cell (mark (.inl i))).finsetCells := by
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((hLiteral i).symm ▸ hx)
    exact (hNested i p).finsetCells_subset hp
  have outside {t u : κ ⊕ τ} (hne : t ≠ u) :
      Disjoint (A.cell (mark t)).finsetCells (A.cell (mark u)).finsetCells :=
    Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (A.disjoint (hMark.ne hne))
      (((A.cell (mark t)).mem_finsetCells_iff x).mp hx) (((A.cell (mark u)).mem_finsetCells_iff x).mp hy)
  constructor
  · intro i x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨A.cell_subset _ (hOut i hx), ?_⟩
    intro h
    obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (outside (Sum.inl_ne_inr : (Sum.inl i : κ ⊕ τ) ≠ Sum.inr t))
      (hOut i hx) ((hOldNest t p).finsetCells_subset h)
  constructor
  · intro i j hij
    exact (outside (fun h => hij (Sum.inl.inj h))).mono (hOut i) (hOut j)
  · intro hZero
    have hSub : (region \ arrays) \ packets = region \ (arrays ∪ packets) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨⟨hx, ha⟩, hp⟩ => ⟨hx, fun h => h.elim ha hp⟩,
        fun ⟨hx, h⟩ => ⟨⟨hx, fun ha => h (Or.inl ha)⟩, fun hp => h (Or.inr hp)⟩⟩
    rw [hSub, ← hExact] at hZero ⊢
    exact fill A mark n hole hMark hN hCount hNest hW hHC hSep hZero

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveNativeBranchBulk_three_p2mProof_a0b4ad7b98ac := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveNativeBranchBulk_three_p2mProof_a0b4ad7b98ac
