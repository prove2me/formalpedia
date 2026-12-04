-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveStationaryAtlas_three_periodBound
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:39:08.36568+00:00
-- url     : https://prove2.me/submissions/922e8ea8-840e-4097-be51-7b83447621f5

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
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
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Theorems.hex_d4.hex_d3.Thm_ContinuousRectangleTilings_exists_retainedEnclosureAtlas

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



end ContinuousRectangleTilings

end

/-! Internal physical holes inherit legal chart clearance from selected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.closedFace_of_ambient {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (v : Fin A.count) (axis : Fin 3) (upper : Bool)
    (hFace : if upper then (A.cell v).upper axis = ambient.upper axis
      else (A.cell v).lower axis = ambient.lower axis) : A.closedFace v axis upper := by
  intro w _
  have hPos (j : Fin 3) : (A.cell w).lower j < (A.cell w).upper j := by have hh := A.width w j; omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset w).trans hInside) axis
  have hp := hPos axis
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> intro he <;> omega

theorem ExteriorFatChart.holeClear_of_ambient_margins {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (clearance : ℕ) (v : Fin A.count) (H : HalfOpenLatticeBox 3)
    (hLower : ∀ j, (H.lower j = (A.cell v).lower j ∧ (A.cell v).lower j = ambient.lower j) ∨
      (clearance : ℤ) ≤ H.lower j - (A.cell v).lower j)
    (hUpper : ∀ j, (H.upper j = (A.cell v).upper j ∧ (A.cell v).upper j = ambient.upper j) ∨
      (clearance : ℤ) ≤ (A.cell v).upper j - H.upper j) : A.HoleClear clearance v H := by
  intro j
  constructor
  · rcases hLower j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j false hB⟩
    · exact Or.inr hg
  · rcases hUpper j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j true hB⟩
    · exact Or.inr hg





end ContinuousRectangleTilings

end

/-! Group actual bounded stationary obstacles by their real chart owners. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Several original physical or array boxes may have the same owner.
Enumerating each actual owner fibre gives a checked per-cell inventory
with precisely the original union; no injective individual-owner map
or preassembled cell catalogue is assumed. -/
theorem ExteriorFatChart.install_ownedHoleFamilies {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {ι : Type} (I : Finset ι) (box : ι → HalfOpenLatticeBox 3)
    (owner : ι → Fin A.count) (oldCount minimum oldBound clearance : ℕ)
    (hCount : I.card ≤ oldCount)
    (hNest : ∀ p ∈ I, (box p).IsNestedIn (A.cell (owner p)))
    (hWidth : ∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ))
    (hClear : ∀ p ∈ I, A.HoleClear clearance (owner p) (box p))
    (hSep : (I : Set ι).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) :
    ∃ (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      (∀ v, n v ≤ oldCount) ∧
      (∀ v p, (H v p).IsNestedIn (A.cell v)) ∧
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ v p, A.HoleClear clearance v (H v p)) ∧
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) ∧
      (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (H v p).finsetCells) =
        I.biUnion (fun p => (box p).finsetCells) := by
  let fibre (v : Fin A.count) := I.filter fun p => owner p = v
  let n (v : Fin A.count) := (fibre v).card
  let e (v : Fin A.count) : Fin (n v) ≃ ↥(fibre v) := (fibre v).equivFin.symm
  let H (v : Fin A.count) (j : Fin (n v)) := box (e v j).val
  have hMem (v : Fin A.count) (j : Fin (n v)) :
      (e v j).val ∈ I ∧ owner (e v j).val = v := Finset.mem_filter.mp (e v j).property
  refine ⟨n, H, fun v => (Finset.card_filter_le _ _).trans hCount, ?_, ?_, ?_, ?_, ?_⟩
  · intro v p
    simpa only [(hMem v p).2] using hNest _ (hMem v p).1
  · intro v p
    exact hWidth _ (hMem v p).1
  · intro v p
    simpa only [(hMem v p).2] using hClear _ (hMem v p).1
  · intro v p q hn
    exact hSep (hMem v p).1 (hMem v q).1
      (fun he => hn ((e v).injective (Subtype.ext he)))
  · ext u
    constructor
    · intro hu
      obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨(e v p).val, (hMem v p).1, hu⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      have hm : p ∈ fibre (owner p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨owner p, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨(e (owner p)).symm ⟨p, hm⟩, Finset.mem_univ _, ?_⟩⟩
      simpa only [H, Equiv.apply_symm_apply] using hu

theorem TwoAxisCondition.exists_positiveOwnedChartHoleFamilies_three_periodBound
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧ ∀ N oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {ι : Type}
      (I : Finset ι) (box : ι → HalfOpenLatticeBox 3) (owner : ι → Fin A.count),
      A.count ≤ N → I.card ≤ oldCount →
      (∀ p ∈ I, (box p).IsNestedIn (A.cell (owner p))) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
        (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, A.HoleClear clearance (owner p) (box p)) →
      ((I : Set ι).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ I.biUnion (fun p => (box p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ I.biUnion (fun p => (box p).finsetCells)) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three_periodBound
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, hMinimumPeriod, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, fill⟩ := fill N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro region A ι I box owner hN hCount hNest hWidth hClear hSep hZero
  obtain ⟨n, H, hCount', hNest', hWidth', hClear', hSep', hLiteral⟩ :=
    A.install_ownedHoleFamilies I box owner oldCount minimum oldBound clearance hCount hNest hWidth hClear hSep
  have hResult := fill A id n H Function.injective_id hN hCount' hNest' hWidth' hClear' hSep'
  rw [hLiteral] at hResult
  exact hResult hZero



end ContinuousRectangleTilings

end

/-! The exterior chart requires separation of actual endpoints. -/
set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedRodExterior





theorem EndpointGaps.of_allowed {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (box : ι → HalfOpenLatticeBox 3) (fat : ℕ) (allowed : Fin 3 → ℤ → Prop)
    (hWall : ∀ j, allowed j (B.lower j) ∧ allowed j (B.upper j))
    (hBox : ∀ p ∈ I, ∀ j, allowed j ((box p).lower j) ∧ allowed j ((box p).upper j))
    (hGap : ∀ j x y, allowed j x → allowed j y → x < y → (fat : ℤ) ≤ y - x) :
    EndpointGaps I B box fat := by
  classical
  have hAt (j : Fin 3) (z : ℤ) (hz : z ∈ endpointLevels I B box j) : allowed j z := by
    simp only [endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with rfl | rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hWall j).1
    · exact (hWall j).2
    · exact (hBox p hp j).1
    · exact (hBox p hp j).2
  exact fun j x y hx hy hxy => hGap j x y (hAt j x hx) (hAt j y hy) hxy





end ContinuousRectangleTilings.ProjectedRodExterior

/-! Keep the ordinary coarse grid and admit compatible physical wall insets. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



namespace CommonAtlasCuts





theorem endpoint_gaps {ι : Type} {B : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat : ℕ}
    (A : CommonAtlasCuts B phase mesh fat) (I : Finset ι) (box : ι → HalfOpenLatticeBox 3)
    (hBox : ∀ p ∈ I, ∀ j, A.allowed j ((box p).lower j) ∧ A.allowed j ((box p).upper j)) :
    ProjectedRodExterior.EndpointGaps I B box fat :=
  ProjectedRodExterior.EndpointGaps.of_allowed I B box fat A.allowed
    (fun j => ⟨A.regular j _ (Or.inl rfl), A.regular j _ (Or.inr (Or.inl rfl))⟩)
    hBox A.gap

end CommonAtlasCuts







end ContinuousRectangleTilings

end

/-! Fill the exact complement of protected lanes and literal bounded holes. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

/-- Choose the cut thickness after the finite registry size while retaining
the early minimum for each bounded physical hole. The long reservations
can use wall-phase cuts; bounded originals are restored as holes in whole
owner cells, so a distant rod's coordinate cuts never cut an old hole. -/
theorem TwoAxisCondition.exists_positiveStationaryAtlas_three_periodBound_p2mProof_b85ecb907554
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
      ∀ longCount oldCount oldBound : ℕ,
      ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (E : V → HalfOpenLatticeBox 3)
        (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (phase : Site 3) (mesh : ℕ),
      let omitted := Finset.univ.biUnion fun p => (E p).finsetCells
      let physical := I.biUnion fun p => (old p).finsetCells
      Fintype.card V ≤ longCount → I.card ≤ oldCount →
      max fat clearance ≤ mesh →
      (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
      StationaryAtlasCuts B phase mesh fat E →
      (∀ p, (E p).IsNestedIn B) → (∀ p j, (E p).lower j < (E p).upper j) →
      (∀ p, NonspanningTwo B (E p)) → (Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
      (∀ p ∈ I, (old p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
        ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
      (∀ p ∈ I, ∀ q, (old p).SeparatedBy (E q) (4 * (mesh : ℤ) + 1)) →
      finiteRegionCharge Q (B.finsetCells \ (omitted ∪ physical)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (omitted ∪ physical)) := by
  obtain ⟨D, hD, setup⟩ := hQ.exists_positiveOwnedChartHoleFamilies_three_periodBound
  refine ⟨D, hD, fun M hM hMD => ?_⟩
  obtain ⟨minimum, hMinimum, hMinimumPeriod, setup⟩ := setup M hM hMD
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun longCount oldCount oldBound => ?_⟩
  let n := 2 * (longCount + oldCount) + 2
  let N := (n * n) ^ 3 + oldCount
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := setup N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro V ι _ B E I old phase mesh omitted physical hLongCount hCount hMesh hLarge hCuts
    hENest hEPos hESpan hEPair hOldNest hOldSize hOldWall hOldPair hOldClear hZero
  letI : DecidableEq (V ⊕ ι) := Classical.decEq _
  have hFatMesh : fat ≤ mesh := (le_max_left _ _).trans hMesh
  have hClearMesh : clearance ≤ mesh := (le_max_right _ _).trans hMesh
  have hMeshPos := hFat.trans_le hFatMesh
  obtain ⟨atlas, hAtlas⟩ := hCuts
  let J := (Finset.univ : Finset V).disjSum I
  let K := (∅ : Finset V).disjSum I
  have hK : K ⊆ J := by
    rintro (p | p) hp
    · exact (Finset.notMem_empty p (Finset.inl_mem_disjSum.mp hp)).elim
    · exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hp)
  let raw (p : ↥I) := old p.val
  have hRawPos (p : ↥I) (j : Fin 3) : (raw p).lower j < (raw p).upper j := by
    have h := (hOldSize p.val p.property j).1
    have hm := Int.natCast_pos.mpr hMinimum
    exact lt_of_sub_pos (hm.trans_le h)
  have build (p : ↥I) := exists_phaseEnclosure_with_near_walls B (raw p) phase mesh fat hMeshPos hFatMesh
    (hOldNest p.val p.property) (hRawPos p)
  choose room hRoom using build
  let chosen (p : ι) := if hp : p ∈ I then room ⟨p, hp⟩ else B
  have hChosen (p : ι) (hp : p ∈ I) : chosen p = room ⟨p, hp⟩ := dif_pos hp
  let box : V ⊕ ι → HalfOpenLatticeBox 3 := Sum.elim E chosen
  have hBPos (j : Fin 3) : B.lower j < B.upper j := by
    have h := hLarge j
    have h₁ := Int.natCast_nonneg oldBound
    have h₂ := Int.natCast_nonneg mesh
    omega
  have hRooms (p : ι) (hp : p ∈ I) := hRoom ⟨p, hp⟩
  have hStep (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (old p).lower j - (chosen p).lower j ≤ 4 * (mesh : ℤ) ∧
      (chosen p).upper j - (old p).upper j ≤ 4 * (mesh : ℤ) := by
    rw [hChosen p hp]
    exact (hRooms p hp).2.2.2.1 j
  have hAllowed (p : V ⊕ ι) (hp : p ∈ J) (j : Fin 3) :
      atlas.allowed j ((box p).lower j) ∧ atlas.allowed j ((box p).upper j) := by
    cases p with
    | inl p => exact hAtlas p j
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      change atlas.allowed j ((chosen p).lower j) ∧ atlas.allowed j ((chosen p).upper j)
      rw [hChosen p hm]
      exact ⟨atlas.regular j _ ((hRooms p hm).2.2.1 j).1,
        atlas.regular j _ ((hRooms p hm).2.2.1 j).2⟩
  have hJNest (p : V ⊕ ι) (hp : p ∈ J) : (box p).IsNestedIn B := by
    cases p with
    | inl p => exact hENest p
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      change (chosen p).IsNestedIn B
      rw [hChosen p hm]
      exact (hRooms p hm).2.1
  have hJPos (p : V ⊕ ι) (hp : p ∈ J) (j : Fin 3) : (box p).lower j < (box p).upper j := by
    cases p with
    | inl p => exact hEPos p j
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      change (chosen p).lower j < (chosen p).upper j
      rw [hChosen p hm]
      have h := (hRooms p hm).1 j
      exact h.1.trans_lt ((hRawPos ⟨p, hm⟩ j).trans_le h.2.2)
  have hJSpan (p : V ⊕ ι) (hp : p ∈ J) : NonspanningTwo B (box p) := by
    cases p with
    | inl p => exact hESpan p
    | inr p =>
      have hm := Finset.inr_mem_disjSum.mp hp
      have hFree (j : Fin 3) : B.lower j < (chosen p).lower j ∨ (chosen p).upper j < B.upper j := by
        have h := (hOldSize p hm j).2
        have h₁ := hStep p hm j
        have h₂ := hLarge j
        omega
      exact ⟨0, 1, by decide, hFree 0, hFree 1⟩
  have hAway (p : ι) (hp : p ∈ I) (q : V) : (chosen p).SeparatedBy (E q) 1 := by
    obtain ⟨j, hj | hj⟩ := hOldClear p hp q
    all_goals
      have h := hStep p hp j
      exact ⟨j, by first | exact Or.inl (by omega) | exact Or.inr (by omega)⟩
  have hJPair : (J : Set (V ⊕ ι)).Pairwise fun p q => (box p).SeparatedBy (box q) 1 := by
    rintro (p | p) hp (q | q) hq hn
    · exact hEPair (fun h => hn (congrArg Sum.inl h))
    · obtain ⟨j, hj⟩ := hAway q (Finset.inr_mem_disjSum.mp hq) p
      exact ⟨j, hj.symm⟩
    · exact hAway p (Finset.inr_mem_disjSum.mp hp) q
    · have hp' := Finset.inr_mem_disjSum.mp hp
      have hq' := Finset.inr_mem_disjSum.mp hq
      change (chosen p).SeparatedBy (chosen q) 1
      obtain ⟨j, hj | hj⟩ := hOldPair hp' hq' (fun h => hn (congrArg Sum.inr h))
      all_goals
        have h₁ := hStep p hp' j
        have h₂ := hStep q hq' j
        exact ⟨j, by first | exact Or.inl (by omega) | exact Or.inr (by omega)⟩
  obtain ⟨A, hA, hFind⟩ := exists_retainedEnclosureAtlas B J K box fat hK hBPos
    (atlas.endpoint_gaps J box hAllowed) hJNest hJPos hJSpan hJPair
  have hN : A.count ≤ N := by
    have hJC : J.card ≤ longCount + oldCount := by
      simp only [J, Finset.card_disjSum, Finset.card_univ]
      exact Nat.add_le_add hLongCount hCount
    have hKC : K.card ≤ oldCount := by simpa [K] using hCount
    exact hA.trans (by dsimp [N, n]; gcongr)
  have hOwned (p : ↥I) : ∃ v, A.cell v = chosen p.val :=
    hFind (.inr p.val) (Finset.inr_mem_disjSum.mpr p.property)
  choose owner hOwner using hOwned
  let ownerAll (p : ι) := if hp : p ∈ I then owner ⟨p, hp⟩ else A.root
  have hCell (p : ι) (hp : p ∈ I) : A.cell (ownerAll p) = room ⟨p, hp⟩ := by
    rw [show ownerAll p = owner ⟨p, hp⟩ from dif_pos hp, hOwner, hChosen p hp]
  have hOldIn (p : ι) (hp : p ∈ I) : (old p).IsNestedIn (A.cell (ownerAll p)) := by
    rw [hCell p hp]
    exact (hRooms p hp).1
  have hLegal (p : ι) (hp : p ∈ I) : A.HoleClear clearance (ownerAll p) (old p) := by
    apply A.holeClear_of_ambient_margins (Int.natCast_pos.mpr hFat) B Finset.sdiff_subset
    · intro j
      rw [hCell p hp]
      have h := (hRooms p hp).2.2.2.2.1 j
      change (if (old p).lower j - B.lower j < 4 * (mesh : ℤ) then (room ⟨p, hp⟩).lower j = B.lower j
        else (mesh : ℤ) ≤ (old p).lower j - (room ⟨p, hp⟩).lower j ∧ _) at h
      split_ifs at h
      · rcases (hOldWall p hp j).1 with hw | hg
        · exact Or.inl ⟨hw.trans h.symm, h⟩
        · exact Or.inr (by rwa [h])
      · exact Or.inr ((Int.ofNat_le.mpr hClearMesh).trans h.1)
    · intro j
      rw [hCell p hp]
      have h := (hRooms p hp).2.2.2.2.2 j
      change (if B.upper j - (old p).upper j < 4 * (mesh : ℤ) then (room ⟨p, hp⟩).upper j = B.upper j
        else (mesh : ℤ) ≤ (room ⟨p, hp⟩).upper j - (old p).upper j ∧ _) at h
      split_ifs at h
      · rcases (hOldWall p hp j).2 with hw | hg
        · exact Or.inl ⟨hw.trans h.symm, h⟩
        · exact Or.inr (by rwa [h])
      · exact Or.inr ((Int.ofNat_le.mpr hClearMesh).trans h.1)
  have hResidual : cohortCommonExterior B (J \ K) box \ physical = B.finsetCells \ (omitted ∪ physical) := by
    have hOmit : (J \ K).biUnion (fun p => (box p).finsetCells) = omitted := by
      ext u
      constructor
      · rintro hu
        obtain ⟨p | p, hp, hx⟩ := Finset.mem_biUnion.mp hu
        · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩
        · exact ((Finset.mem_sdiff.mp hp).2
            (Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp (Finset.mem_sdiff.mp hp).1))).elim
      · rintro hu
        obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, Finset.mem_sdiff.mpr
          ⟨Finset.inl_mem_disjSum.mpr (Finset.mem_univ _),
            fun hp => Finset.notMem_empty p (Finset.inl_mem_disjSum.mp hp)⟩, hx⟩
    rw [cohortCommonExterior, hOmit]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsep : (I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (clearance : ℤ) := by
    intro p hp q hq hn
    apply (hOldPair hp hq hn).lower_gap
    have h := Int.ofNat_le.mpr hClearMesh
    have hm := Int.natCast_nonneg mesh
    omega
  have hFill := fill A I old ownerAll hN hCount hOldIn hOldSize hLegal hsep (hResidual.symm ▸ hZero)
  exact hResidual ▸ hFill



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveStationaryAtlas_three_periodBound_p2mProof_b85ecb907554 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveStationaryAtlas_three_periodBound_p2mProof_b85ecb907554
