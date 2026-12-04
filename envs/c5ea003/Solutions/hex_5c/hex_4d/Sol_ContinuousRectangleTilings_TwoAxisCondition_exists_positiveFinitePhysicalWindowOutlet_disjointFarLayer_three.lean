-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:18:57.818484+00:00
-- url     : https://prove2.me/submissions/796174dc-a94c-41df-a162-beeb9a4ddb6a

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Theorems.hex_60.hex_52.Thm_ContinuousRectangleTilings_DirectedFacePacket_exists_closedFaceWindowInventory
import Theorems.hex_1c.hex_b6.Thm_ContinuousRectangleTilings_ExteriorFatChart_closedFace_of_full_obstacle

/-! Positive clearances between literal face windows and their carrier boxes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





namespace FatFaceFrame

variable {V : Type*} {cell : V → HalfOpenLatticeBox 3} {D : ℕ}







end FatFaceFrame



/-- Fat face requests may be placed with a genuine positive frame margin.
The lane count is chosen before the frame clearance or placement. -/
theorem TwoAxisCondition.exists_uniform_directedFacePackets_with_margin {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (Q : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} (cell : V → HalfOpenLatticeBox 3) {u v : V}
      (gap : ℕ) (W : OrientedFatFaceFrame cell (a * M + gap) u v)
      (q : RectangleChargeRing P), q ∈ Q →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        W.frame.box.upper j - W.frame.box.lower j) →
      ∃ T : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap,
        ∀ k j, W.frame.box.lower j + (gap : ℤ) ≤ (T.boxes k).lower j ∧
          (T.boxes k).upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
  obtain ⟨K, hK⟩ := hP.exists_uniform_directedFacePackets M a hMpos ha haM hM Q
  refine ⟨K, fun {V} cell {u v} gap W q hq hwide => ?_⟩
  let I := W.trim (a * M) gap le_rfl
  have hslots (j : Fin 3) (hj : j ≠ I.frame.axis) :
      ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ I.frame.box.upper j - I.frame.box.lower j := by
    change _ ≤ (W.frame.trim (a * M) gap le_rfl).box.upper j -
      (W.frame.trim (a * M) gap le_rfl).box.lower j
    rw [W.frame.trim_tangent_width (a * M) gap le_rfl hj]
    have hp := hwide j hj
    omega
  obtain ⟨T⟩ := hK cell I q hq gap hslots
  refine ⟨T, fun k j => ?_⟩
  have hsub : (T.boxes k).finsetCells ⊆ I.frame.box.finsetCells := fun _ hu =>
    T.inside (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩)
  have hpos (j : Fin 3) : (T.boxes k).lower j < (T.boxes k).upper j := by
    have h := (T.thickness k j).1
    omega
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hpos hsub j
  have hc := W.frame.trim_clearance (a * M) gap le_rfl j
  change _ ≤ I.frame.box.lower j ∧ I.frame.box.upper j + (gap : ℤ) ≤ _ at hc
  omega



end ContinuousRectangleTilings

end

/-! A bounded local chart sends exactly its own projected charge through a literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.charge_mem_boundedCatalogue {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {N : ℕ} (hN : A.count ≤ N) :
    finiteRegionCharge P region ∈ boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N := by
  rw [← A.cover]
  apply hP.boxUnion_charge_mem_boundedCatalogue_three M hMpos hM hN
  intro v _ w _ hne
  exact Finset.disjoint_left.mpr (fun x hv hw =>
    Set.disjoint_left.mp (A.disjoint hne) (((A.cell v).mem_finsetCells_iff x).mp hv)
      (((A.cell w).mem_finsetCells_iff x).mp hw))

namespace ExteriorFatChart

variable {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)



end ExteriorFatChart








end ContinuousRectangleTilings

end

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

/-! A positive outlet from a marked tall cell while all other chart apertures stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

/-- A smaller emitting box shares its complete face with the far layer.
The normal cut and the tangential window are both literal. -/
theorem HalfOpenLatticeBox.exists_partialFarLayerFrame
    (R B : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool) (height D : ℕ)
    (hInside : B.IsNestedIn R)
    (hFace : if reflected then B.lower i = R.lower i else B.upper i = R.upper i)
    (hDepth : (D : ℤ) ≤ B.upper i - B.lower i) (hHeight : D ≤ height) :
    let C := R.farLayerBox i reflected height
    ∃ W : OrientedFatFaceFrame (fun b : Bool => if b then C else B) D false true,
      W.frame.axis = i ∧ W.frame.level = (if reflected then R.lower i else R.upper i) ∧
      ∀ j ≠ i, W.frame.box.upper j - W.frame.box.lower j = B.upper j - B.lower j - 2 * (D : ℤ) := by
  intro C
  let cell (b : Bool) := if b then C else B
  have hTangent (j : Fin 3) (hj : j ≠ i) : C.lower j = R.lower j ∧ C.upper j = R.upper j := by
    simp [C, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hHeight' : (D : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hHeight
  cases reflected
  · have hPlane : B.upper i = R.upper i := hFace
    have hCPlane : C.lower i = R.upper i := by simp [C]
    let F : FatFaceFrame cell D := FatFaceFrame.of_sharedFace false true i (R.upper i) hPlane hCPlane
      (by change B.lower i ≤ R.upper i - (D : ℤ); omega)
      (by change R.upper i + (D : ℤ) ≤ C.upper i; simp [C, add_le_add_iff_left, hHeight'])
    refine ⟨⟨F, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl, fun j hj => ?_⟩
    have hn := hInside j
    simp only [F, FatFaceFrame.of_sharedFace, if_neg hj, cell, Bool.false_eq_true, if_false,
      if_true, (hTangent j hj).1, (hTangent j hj).2, min_eq_left hn.2.2, max_eq_left hn.1]
    omega
  · have hPlane : B.lower i = R.lower i := hFace
    have hCPlane : C.upper i = R.lower i := by simp [C]
    let F : FatFaceFrame cell D := FatFaceFrame.of_sharedFace true false i (R.lower i) hCPlane hPlane
      (by change C.lower i ≤ R.lower i - (D : ℤ); simp [C]; omega)
      (by change R.lower i + (D : ℤ) ≤ B.upper i; omega)
    refine ⟨⟨F, Or.inr ⟨rfl, rfl⟩⟩, rfl, rfl, fun j hj => ?_⟩
    have hn := hInside j
    simp only [F, FatFaceFrame.of_sharedFace, if_neg hj, cell, Bool.false_eq_true, if_false,
      if_true, (hTangent j hj).1, (hTangent j hj).2, min_eq_right hn.2.2, max_eq_right hn.1]
    omega





attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree





end ContinuousRectangleTilings

end

/-! Incoming source fragments may occupy a chosen proper emitting subwindow. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.exists_closedFaceSourceWindowInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap clear : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (v : Fin A.count) (upper : Bool) (hGap : clear ≤ gap)
    (hNormal : (A.cell v).lower W.frame.axis ≤ (cell src).lower W.frame.axis ∧
      (cell src).upper W.frame.axis ≤ (A.cell v).upper W.frame.axis)
    (hTangent : ∀ j ≠ W.frame.axis, (A.cell v).lower j ≤ W.frame.box.lower j ∧
      W.frame.box.upper j ≤ (A.cell v).upper j)
    (hLevel : W.frame.level = if upper then (cell src).upper W.frame.axis
      else (cell src).lower W.frame.axis)
    (hShared : if upper then (cell src).upper W.frame.axis = (A.cell v).upper W.frame.axis
      else (cell src).lower W.frame.axis = (A.cell v).lower W.frame.axis)
    (hClosed : A.closedFace v W.frame.axis upper)
    (hPos : (cell src).lower W.frame.axis < (cell src).upper W.frame.axis) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell src).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  let X : OrientedFatFaceFrame cell (a * M + gap) dst src := ⟨W.frame, W.incident.symm⟩
  let Q : DirectedFacePacket (K := K) P (X.trim (a * M) gap le_rfl) (-q) gap :=
    { count := packet.count
      count_le := packet.count_le
      boxes := packet.boxes
      disjoint := packet.disjoint
      separated := packet.separated
      thickness := packet.thickness
      cross := packet.cross
      inside := packet.inside
      incident := by rw [Finset.union_comm]; exact packet.incident
      positive := packet.positive
      sourceCharge := by rw [neg_neg]; exact packet.targetCharge
      targetCharge := packet.sourceCharge }
  exact Q.exists_closedFaceWindowInventory X ha A v upper hGap hNormal hTangent hLevel hShared hClosed hPos

end ContinuousRectangleTilings

end

/-! Positive outlets retaining a fixed finite family of whole physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree



/-- The minimum thickness of the physical old hole is chosen before its
bound and before the late packet separation. The old hole is never cut. -/
theorem TwoAxisCondition.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three_p2mProof_3a61a6fd7f19
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (oldMark sourceMark : Fin A.count) (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3)
        (source : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      oldMark ≠ sourceMark → oldN ≤ oldCount → A.count ≤ N →
      Disjoint U (R.farLayerBox i reflected height).finsetCells →
      (∀ p, (old p).IsNestedIn (A.cell oldMark)) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, A.HoleClear clear oldMark (old p)) →
      Pairwise (fun p q => (old p).SeparatedBy (old q) (clear : ℤ)) →
      (A.cell sourceMark).IsNestedIn R → source.IsNestedIn (A.cell sourceMark) →
      (if reflected then source.lower i = R.lower i else source.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ source.upper i - source.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ source.upper j - source.lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.source = source ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, source.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ source.upper j) ∧
        FiniteRegionTiling P ((U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM N oldCount oldBound => ?_⟩
  have ha : 0 < a := hMin.trans_le hMinA
  let alphabet := finitePhysicalOutletAlphabet P M N oldCount
  obtain ⟨K, packets⟩ :=
    hP.exists_uniform_directedFacePackets_with_margin M a M.pos ha haM hM alphabet
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill N (max K oldCount) (max oldBound (2 * (a * M)))
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh U R A w v oldN old source i reflected hNe hOldCount hN hFar hOldNest hOldWidth hOldClear
    hOldSep hNest hSource hFace hDepth hWidth
  let oldRegion := Finset.univ.biUnion fun p => (old p).finsetCells
  have hOldDisjoint : (Set.univ : Set (Fin oldN)).PairwiseDisjoint (fun p => (old p).finsetCells) := by
    intro p _ r _ hpr
    exact (hOldSep hpr).disjoint_finsetCells (Int.natCast_nonneg clear)
  let C := R.farLayerBox i reflected height
  let cell (b : Bool) := if b then C else source
  have hSourceR : source.IsNestedIn R := fun j =>
    ⟨(hNest j).1.trans (hSource j).1, (hSource j).2.1, (hSource j).2.2.trans (hNest j).2.2⟩
  obtain ⟨W, hAxis, hLevel, hWin⟩ :=
    R.exists_partialFarLayerFrame source i reflected height (a * M + gap) hSourceR hFace hDepth hh
  let q := finiteRegionCharge P oldRegion - finiteRegionCharge P U
  have hMem : q ∈ alphabet := by
    apply Finset.mem_image.mpr
    refine ⟨(finiteRegionCharge P U, finiteRegionCharge P oldRegion), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨A.charge_mem_boundedCatalogue hP M M.pos hM hN,
      hP.boxUnion_charge_mem_boundedCatalogue_three M M.pos hM hOldCount old hOldDisjoint⟩
  have hWide (j : Fin 3) (hj : j ≠ W.frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j := by
    have hj' : j ≠ i := by simpa only [hAxis] using hj
    rw [hWin j hj']
    have h := hWidth j hj'
    omega
  obtain ⟨packet, _⟩ := packets cell gap W q hMem hWide
  have hH : 0 < height := (Nat.mul_pos ha M.pos).trans_le ((Nat.le_add_right _ _).trans hh)
  let out : ExteriorReceiver P M a K gap R := ⟨source, i, reflected, height, hH, W, q, packet, hAxis, hLevel⟩
  have hFrame (j : Fin 3) (hj : j ≠ W.frame.axis) :
      source.lower j ≤ W.frame.box.lower j ∧ W.frame.box.upper j ≤ source.upper j := by
    have hi := W.frame.inset j hj
    have hD : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
    rcases (W.key_pair false).mpr (Or.inl rfl) with he | he
    · rw [← he] at hi
      change source.lower j + _ ≤ _ ∧ _ ∧ _ ≤ source.upper j ∧ _ at hi
      omega
    · rw [← he] at hi
      change _ ∧ source.lower j + _ ≤ _ ∧ _ ∧ _ ≤ source.upper j at hi
      omega
  have hDisj : Disjoint U C.finsetCells := hFar
  have hCpos (j : Fin 3) : C.lower j < C.upper j := by
    by_cases hj : j = i
    · subst j
      have hp : (0 : ℤ) < height := Int.natCast_pos.mpr hH
      cases reflected <;> simp [C] <;> omega
    · have hF : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
      have hn := hNest j
      have hw := A.width v j
      change (R.farLayerBox i reflected height).lower j < (R.farLayerBox i reflected height).upper j
      simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      omega
  have hHostFace : if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i := by
    have hn := hNest i
    have hs := hSource i
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> omega
  have hClose : A.closedFace v i (!reflected) := by
    apply A.closedFace_of_full_obstacle (Int.natCast_pos.mpr hFat) v C i (!reflected) hDisj hCpos
    · intro j hj
      simpa [C, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        using And.intro (hNest j).1 (hNest j).2.2
    · cases reflected <;> simpa [C] using hHostFace
  have hActual : W.frame.level = if !reflected then source.upper W.frame.axis else source.lower W.frame.axis := by
    rw [hAxis]
    cases reflected <;> simp at hLevel hFace ⊢ <;> omega
  have hShared : if !reflected then source.upper W.frame.axis = (A.cell v).upper W.frame.axis
      else source.lower W.frame.axis = (A.cell v).lower W.frame.axis := by
    rw [hAxis]
    cases reflected <;> simp at hFace hHostFace ⊢ <;> omega
  have hSrcPos : source.lower W.frame.axis < source.upper W.frame.axis := by
    rw [hAxis]
    have hapos : (0 : ℤ) < a * (M : ℕ) := by exact_mod_cast Nat.mul_pos ha M.pos
    have hgpos : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
    push_cast at hDepth
    omega
  obtain ⟨H, hUnion, hNested, hThickness, hHoleClear, hSep⟩ :=
    packet.exists_closedFaceSourceWindowInventory W ha A v (!reflected) hg
      ⟨(hSource W.frame.axis).1, (hSource W.frame.axis).2.2⟩
      (fun j hj => ⟨(hSource j).1.trans (hFrame j hj).1, (hFrame j hj).2.trans (hSource j).2.2⟩)
      hActual hShared (hAxis.symm ▸ hClose) hSrcPos
  let incoming := source.finsetCells ∩ packet.region
  change (Finset.univ.biUnion fun p => (H p).finsetCells) = incoming at hUnion
  have hSourceU : source.finsetCells ⊆ U := hSource.finsetCells_subset.trans (A.cell_subset v)
  have hIn : incoming ⊆ U := Finset.inter_subset_left.trans hSourceU
  have hOldIn : oldRegion ⊆ U := by
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    exact (A.cell_subset w) ((hOldNest p).finsetCells_subset hp)
  have hIO : Disjoint incoming oldRegion := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ho
    exact Set.disjoint_left.mp (A.disjoint hNe.symm)
      (((A.cell v).mem_finsetCells_iff x).mp
        (hSource.finsetCells_subset (Finset.mem_inter.mp hx).1))
      (((A.cell w).mem_finsetCells_iff x).mp ((hOldNest p).finsetCells_subset hp))
  let mark : Bool → Fin A.count := fun b => if b then v else w
  let n : Bool → ℕ := fun b => if b then packet.count else oldN
  let holes : ∀ b : Bool, Fin (n b) → HalfOpenLatticeBox 3 := fun b =>
    match b with
    | false => old
    | true => H
  have hExact : (Finset.univ.biUnion fun b => Finset.univ.biUnion fun p => (holes b p).finsetCells) =
      oldRegion ∪ incoming := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨b, p, hp⟩
      cases b
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
      · exact Or.inr (hUnion ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
    · rintro (ho | hin)
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ho
        exact ⟨false, p, hp⟩
      · rw [← hUnion] at hin
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hin
        exact ⟨true, p, hp⟩
  have hMarkInj : Function.Injective mark := by
    intro b c he
    cases b <;> cases c
    · rfl
    · exact (hNe he).elim
    · exact (hNe he.symm).elim
    · rfl
  have hFill := fill A mark n holes hMarkInj hN
    (fun b => by cases b; exact hOldCount.trans (le_max_right _ _); exact packet.count_le.trans (le_max_left _ _))
    (fun b => by cases b; exact hOldNest; exact hNested)
    (fun b => by
      cases b
      · intro p j
        exact ⟨(hOldWidth p j).1, (hOldWidth p j).2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
      · intro p j
        exact ⟨(Int.ofNat_le.mpr hMinA).trans (hThickness p j).1,
          (hThickness p j).2.trans (Int.ofNat_le.mpr (le_max_right _ _))⟩)
    (fun b => by cases b; exact hOldClear; exact hHoleClear)
    (fun b => by
      cases b
      · exact hOldSep
      · exact hSep)
  rw [hExact] at hFill
  have hZero : finiteRegionCharge P (U \ (oldRegion ∪ incoming)) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.union_subset hOldIn hIn),
      finiteRegionCharge_union _ _ _ hIO.symm]
    have hc : finiteRegionCharge P incoming = -q := packet.sourceCharge
    rw [hc]
    dsimp [q]
    ring
  have hApart : Disjoint (U \ (oldRegion ∪ incoming)) packet.region := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    have hU := (Finset.mem_sdiff.mp hx).1
    rcases Finset.mem_union.mp (packet.incident hp) with he | he
    · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, hp⟩))
    · exact Finset.disjoint_left.mp hDisj hU he
  have hPacketOld : Disjoint packet.region oldRegion := by
    apply Finset.disjoint_left.mpr
    intro x hp ho
    rcases Finset.mem_union.mp (packet.incident hp) with hs | hc
    · exact Finset.disjoint_left.mp hIO (Finset.mem_inter.mpr ⟨hs, hp⟩) ho
    · exact Finset.disjoint_left.mp hDisj (hOldIn ho) hc
  have hPartition : (U \ (oldRegion ∪ incoming)) ∪ packet.region =
      (U \ oldRegion) ∪ out.output := by
    ext x
    have hI : x ∈ packet.region → x ∈ source.finsetCells ∨ x ∈ C.finsetCells :=
      fun h => Finset.mem_union.mp (packet.incident h)
    have hB : x ∈ source.finsetCells → x ∈ U := fun hx => hSourceU hx
    have hO : x ∈ packet.region → x ∉ oldRegion := fun hp ho => Finset.disjoint_left.mp hPacketOld hp ho
    change _ ↔ x ∈ (U \ oldRegion) ∪ (C.finsetCells ∩ packet.region)
    simp only [incoming, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨hU, hNot⟩ | hp)
      · exact Or.inl ⟨hU, fun ho => hNot (Or.inl ho)⟩
      · rcases hI hp with hs | hc
        · exact Or.inl ⟨hB hs, hO hp⟩
        · exact Or.inr ⟨hc, hp⟩
    · rintro (⟨hU, hNot⟩ | ⟨_, hp⟩)
      · by_cases hp : x ∈ packet.region
        · exact Or.inr hp
        · exact Or.inl ⟨hU, fun h => h.elim hNot (fun hs => hp hs.2)⟩
      · exact Or.inr hp
  refine ⟨out, rfl, rfl, rfl, rfl, fun j hj => hFrame j (by simpa only [hAxis] using hj),
    hPartition ▸ (hFill hZero).union packet.positive hApart, ?_⟩
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hOldIn]
  exact packet.targetCharge.trans (by dsimp [q]; ring)



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three_p2mProof_3a61a6fd7f19 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three_p2mProof_3a61a6fd7f19
