-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.arrayHeightStage_positive
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:55:03.780873+00:00
-- url     : https://prove2.me/submissions/c9842c37-ffec-42dc-ae9b-dbef64d580e0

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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Whole positive stages for original upward updates of physical arrays. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- The projected background is stacked through the full stage. Inside
each active footprint, the single original type fills the exact positive
increment, leaving just the input prefix and the output tail. Setting any
increment to zero keeps that column stationary. -/
theorem arrayHeightStage_positive_p2mProof_34b965a03fb1 {ι : Type*} (I : Finset ι) (i : Fin 4)
    (M scale H : ℕ) (start : ℤ) (base : Finset (Site 3)) (a : ι → Atom P) (inc : ι → ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (hH : M ∣ H)
    (hfit : ∀ j ∈ I, (a j).height + inc j ≤ H)
    (hstep : ∀ j ∈ I, ((a j).tile.val i : ℕ) ∣ inc j)
    (hinside : ∀ j ∈ I, (arrayFootprint i (a j) scale).finsetCells ⊆ base)
    (hdis : (I : Set ι).PairwiseDisjoint (fun j => (arrayFootprint i (a j) scale).finsetCells))
    (hbase : FiniteRegionTiling (deleteAxisPalette P i)
      (base \ I.biUnion (fun j => (arrayFootprint i (a j) scale).finsetCells))) :
    FiniteRegionTiling P
      (extrudedRegion i start H base \
        (I.biUnion (fun j => extrudedRegion i start (a j).height (arrayFootprint i (a j) scale).finsetCells) ∪
          I.biUnion (fun j => extrudedRegion i (start + ((a j).height + inc j : ℕ))
            (H - ((a j).height + inc j)) (arrayFootprint i (a j) scale).finsetCells))) := by
  classical
  let F (j : ι) := (arrayFootprint i (a j) scale).finsetCells
  let fence := I.biUnion F
  let H₀ (j : ι) := (a j).height
  let H₁ (j : ι) := (a j).height + inc j
  let background := extrudedRegion i start H (base \ fence)
  let step (j : ι) := extrudedRegion i (start + (H₀ j : ℤ)) (inc j) (F j)
  let lower (j : ι) := extrudedRegion i start (H₀ j) (F j)
  let upper (j : ι) := extrudedRegion i (start + (H₁ j : ℤ)) (H - H₁ j) (F j)
  have hpart : background ∪ I.biUnion step =
      extrudedRegion i start H base \ (I.biUnion lower ∪ I.biUnion upper) := by
    ext u
    let x := i.removeNth u
    have endpoint (j : ι) (hj : j ∈ I) :
        start + (H₁ j : ℤ) + ((H - H₁ j : ℕ) : ℤ) = start + (H : ℤ) := by
      have hh : H₁ j ≤ H := hfit j hj
      rw [Nat.cast_sub hh]
      ring
    have hnext (j : ι) : start + (H₀ j : ℤ) + (inc j : ℤ) = start + (H₁ j : ℤ) := by
      dsimp [H₀, H₁]
      exact add_assoc _ _ _
    simp only [background, step, lower, upper, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      mem_extrudedRegion, not_or]
    change ((start ≤ u i ∧ u i < start + (H : ℤ) ∧ x ∈ base ∧ x ∉ fence) ∨
      ∃ j ∈ I, start + (H₀ j : ℤ) ≤ u i ∧ u i < start + (H₀ j : ℤ) + (inc j : ℤ) ∧ x ∈ F j) ↔ _
    constructor
    · rintro (⟨hlo, hhi, hb, hf⟩ | ⟨j, hj, hlo, hhi, hx⟩)
      · refine ⟨⟨hlo, hhi, hb⟩, ?_, ?_⟩
        · rintro ⟨k, hk, _, _, hx⟩
          exact hf (Finset.mem_biUnion.mpr ⟨k, hk, hx⟩)
        · rintro ⟨k, hk, _, _, hx⟩
          exact hf (Finset.mem_biUnion.mpr ⟨k, hk, hx⟩)
      · have hj' : (H₁ j : ℤ) ≤ H := by exact_mod_cast hfit j hj
        rw [hnext] at hhi
        refine ⟨⟨by omega, by omega, hinside j hj hx⟩, ?_, ?_⟩
        · rintro ⟨k, hk, _, ht, hkt⟩
          have he : j = k := by
            by_contra hn
            exact Finset.disjoint_left.mp (hdis hj hk hn) hx hkt
          subst k
          omega
        · rintro ⟨k, hk, ht, _, hkt⟩
          have he : j = k := by
            by_contra hn
            exact Finset.disjoint_left.mp (hdis hj hk hn) hx hkt
          subst k
          omega
    · rintro ⟨⟨hlo, hhi, hb⟩, hLower, hUpper⟩
      by_cases hx : x ∈ fence
      · obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
        right
        refine ⟨j, hj, ?_, ?_, hx⟩
        · by_contra! hj'
          exact hLower ⟨j, hj, hlo, hj', hx⟩
        · rw [hnext]
          by_contra! hj'
          exact hUpper ⟨j, hj, hj', endpoint j hj ▸ hhi, hx⟩
      · exact Or.inl ⟨hlo, hhi, hb, hx⟩
  have hbackground : FiniteRegionTiling P background :=
    hbase.extruded i start H (fun R hR => (hM R hR).trans hH)
  have hsingle (j : ι) (hj : j ∈ I) : FiniteRegionTiling P (step j) := by
    obtain ⟨T, _, hd, hc⟩ := exists_arrayPrism_original_grid i (a j) scale
      (start + (H₀ j : ℤ)) (inc j) (hstep j hj)
    change FiniteRegionTiling P
      (extrudedRegion i (start + (H₀ j : ℤ)) (inc j) (arrayFootprint i (a j) scale).finsetCells)
    rw [extrudedRegion_box]
    exact ⟨T, hd, hc⟩
  have hstepDis : (I : Set ι).PairwiseDisjoint step := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hdis hj hk hne) ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2
      ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2
  have hseparate : Disjoint background (I.biUnion step) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2).2
      (Finset.mem_biUnion.mpr ⟨j, hj, ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2⟩)
  exact hpart ▸ hbackground.union (FiniteRegionTiling.biUnion I step hstepDis hsingle) hseparate

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.arrayHeightStage_positive_p2mProof_34b965a03fb1 := @ContinuousRectangleTilings.ProjectedArray.arrayHeightStage_positive_p2mProof_34b965a03fb1
