-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_uniform_mixedStationaryWaiting_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:26:39.083851+00:00
-- url     : https://prove2.me/submissions/d32b637f-74c5-43a5-bb54-ad45a65bfd38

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry

/-! The array and movie charges do not see the temporary long-run reserves. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace ScheduledRunPacket

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {M bottom top expansion minSide maxPorts : ℕ} {band : EventInterval}







end ScheduledRunPacket

/-- Removing any separated family of projected-neutral temporary
reserves preserves the exact charge of the physical projected slice. -/
theorem finiteRegionCharge_sdiff_neutral_reserves {d : ℕ} {P : Finset (Box d)}
    {ι : Type*} (U : Finset (Site d)) (I : Finset ι) (reserve : ι → Finset (Site d))
    (hSub : ∀ p ∈ I, reserve p ⊆ U) (hPair : (I : Set ι).PairwiseDisjoint reserve)
    (hCharge : ∀ p ∈ I, finiteRegionCharge P (reserve p) = 0) :
    finiteRegionCharge P (U \ I.biUnion reserve) = finiteRegionCharge P U := by
  have hU : I.biUnion reserve ⊆ U := Finset.biUnion_subset.mpr hSub
  have hZ : finiteRegionCharge P (I.biUnion reserve) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hPair]
    exact Finset.sum_eq_zero hCharge
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hU, hZ, sub_zero]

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

theorem TwoAxisCondition.exists_positiveOwnedChartHoleFamilies_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ N oldCount oldBound : ℕ,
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
      FiniteRegionTiling P (region \ I.biUnion (fun p => (box p).finsetCells)) :=
  (hP.exists_positiveOwnedChartHoleFamilies_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings

end

/-! Actual bounded physical columns and fixed arrays around parked straight lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem stationaryWaiting_projected_charge_zero {κ : Type*} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (base physical : Finset (Site 3)) (J : Finset κ) (lane : κ → PeriodicMovieClip M movie)
    (A : ArrayBoundary P movie scale) (height : ℕ)
    (hLaneSub : ∀ q ∈ J, (lane q).footprint.finsetCells ⊆ base \ physical)
    (hLanePair : (J : Set κ).PairwiseDisjoint fun q => (lane q).footprint.finsetCells)
    (hA : A.Fits (base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells))) height)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) ∪ A.footprintSupport)) = 0 := by
  have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  have hLaneZero (q : κ) (hq : q ∈ J) :
      finiteRegionCharge (deleteAxisPalette P movie) (lane q).footprint.finsetCells = 0 :=
    (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
      (lane q).footprint (lane q).ordered (lane q).normal (lane q).periodic
  have hLanes := finiteRegionCharge_sdiff_neutral_reserves (base \ physical) J
    (fun q => (lane q).footprint.finsetCells) hLaneSub hLanePair hLaneZero
  have hRegions : (base \ physical) \ J.biUnion (fun q => (lane q).footprint.finsetCells) =
      base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRegions, hZero] at hLanes
  have hSupportSub : A.footprintSupport ⊆ base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hA p hp).2 hu
  have hSupportTile : FiniteRegionTiling (deleteAxisPalette P movie) A.footprintSupport :=
    FiniteRegionTiling.biUnion A.carriers _ A.disjoint (fun p _ => arrayFootprint_positive movie (A.atom p) scale)
  have hArrayZero := finiteRegionCharge_sdiff_of_subset (deleteAxisPalette P movie)
    (base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells))) A.footprintSupport hSupportSub
  rw [hLanes, hSupportTile.charge_eq_zero, sub_zero] at hArrayZero
  have hFinal : (base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells))) \ A.footprintSupport =
      base \ ((physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) ∪ A.footprintSupport) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  exact hFinal ▸ hArrayZero

/-- The checked chart filler consumes one actual mixed finite index
set: original physical columns and literal array carriers. Their owners
need not be distinct. Parked lanes retain arbitrary normal lengths and
are kept outside the bounded native inventory. -/
theorem exists_uniform_mixedStationaryWaiting_four_p2mProof_a737ec906e19 (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ N oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ : Type} (base : Finset (Site 3)) (I : Finset ι) (physicalBox : ι → HalfOpenLatticeBox 3)
      (J : Finset κ) (lane : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
    let physical := I.biUnion fun p => (physicalBox p).finsetCells
    let lanes := J.biUnion fun q => (lane q).footprint.finsetCells
    ∀ chart : ExteriorFatChart fat (base \ lanes),
    ∀ (physicalOwner : ι → Fin chart.count) (arrayOwner : ArrayCarrier P → Fin chart.count),
    let index := I.disjSum A.carriers
    let box := Sum.elim physicalBox (fun p => arrayFootprint movie (A.atom p) scale)
    let owner := Sum.elim physicalOwner arrayOwner
    chart.count ≤ N → I.card + A.carriers.card ≤ oldCount →
    (∀ q ∈ J, (lane q).footprint.finsetCells ⊆ base) →
    ((J : Set κ).PairwiseDisjoint fun q => (lane q).footprint.finsetCells) →
    (∀ p ∈ index, (box p).IsNestedIn (chart.cell (owner p))) →
    (∀ p ∈ index, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ index, chart.HoleClear clearance (owner p) (box p)) →
    ((index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) →
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 →
    ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height → (∀ p ∈ A.carriers, A.height p ≤ height) →
      PositiveArrayStage base A A (extrudedRegion movie start height (physical ∪ lanes)) start height := by
  obtain ⟨D, hD, fill⟩ := (hP.deleteAxisPalette movie).exists_positiveOwnedChartHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hProjected hDM
  refine ⟨minimum, hMinimum, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, fill⟩ := fill N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro ι κ base I physicalBox J lane scale A physical lanes chart physicalOwner arrayOwner index box owner
    hN hCount hLaneInside hLanePair hNest hWidth hClear hSep hZero start height hPeriod hHeights
  have hPhysIndex (p : ι) (hp : p ∈ I) : Sum.inl p ∈ index := Finset.inl_mem_disjSum.mpr hp
  have hArrayIndex (p : ArrayCarrier P) (hp : p ∈ A.carriers) : Sum.inr p ∈ index := Finset.inr_mem_disjSum.mpr hp
  have hNativeInside (p : ι ⊕ ArrayCarrier P) (hp : p ∈ index) : (box p).finsetCells ⊆ base \ lanes :=
    (hNest p hp).finsetCells_subset.trans (chart.cell_subset _)
  have hPhysicalInside : physical ⊆ base \ lanes := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    exact hNativeInside (Sum.inl p) (hPhysIndex p hp)
  have hLaneSub (q : κ) (hq : q ∈ J) : (lane q).footprint.finsetCells ⊆ base \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hLaneInside q hq hu, ?_⟩
    intro hp
    exact (Finset.mem_sdiff.mp (hPhysicalInside hp)).2 (Finset.mem_biUnion.mpr ⟨q, hq, hu⟩)
  have hArrayInside (p : ArrayCarrier P) (hp : p ∈ A.carriers) :
      (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base \ (physical ∪ lanes) := by
    intro u hu
    have hb := Finset.mem_sdiff.mp (hNativeInside (Sum.inr p) (hArrayIndex p hp) hu)
    refine Finset.mem_sdiff.mpr ⟨hb.1, ?_⟩
    intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
      have hd := (hSep (hArrayIndex p hp) (hPhysIndex q hq) (by simp)).disjoint_finsetCells
        (Int.natCast_nonneg clearance)
      exact Finset.disjoint_left.mp hd hu hv
    · exact hb.2 hv
  have hA : A.Fits (base \ (physical ∪ lanes)) height := fun p hp => ⟨hHeights p hp, hArrayInside p hp⟩
  have hCharge := stationaryWaiting_projected_charge_zero hP M hM base physical J lane A height
    hLaneSub hLanePair hA hZero
  have hLiteral : index.biUnion (fun p => (box p).finsetCells) = physical ∪ A.footprintSupport := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      cases p with
      | inl p => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩)
      | inr p => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, hPhysIndex p hp, hu⟩
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨Sum.inr p, hArrayIndex p hp, hu⟩
  have hRegion : (base \ lanes) \ index.biUnion (fun p => (box p).finsetCells) =
      base \ ((physical ∪ lanes) ∪ A.footprintSupport) := by
    rw [hLiteral]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hNativeCount : index.card ≤ oldCount := by
    simpa only [index, Finset.card_disjSum] using hCount
  have hTile := fill chart index box owner hN hNativeCount hNest hWidth hClear hSep (hRegion.symm ▸ hCharge)
  rw [hRegion] at hTile
  have hReserved : physical ∪ lanes ⊆ base := Finset.union_subset
    (hPhysicalInside.trans Finset.sdiff_subset) (Finset.biUnion_subset.mpr hLaneInside)
  exact PositiveArrayStage.constantInventory_of_projected_tiling M A base (physical ∪ lanes) start height
    (fun R hR => hM R hR movie) hPeriod hReserved hA hTile

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_uniform_mixedStationaryWaiting_four_p2mProof_a737ec906e19 := @ContinuousRectangleTilings.ProjectedArray.exists_uniform_mixedStationaryWaiting_four_p2mProof_a737ec906e19
