-- Prove2me | Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
-- name    : RectangleTilingsOuterCapEndpointArrays
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:37:33.393073+00:00
-- url     : https://prove2.me/theorems/30e5a3a3-72b5-573e-b485-d7f2b813fedb
-- title:
--   RectangleTilingsOuterCapEndpointArrays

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
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e8.hex_c0.Def_RectangleTilingsProjectedFootprintRepresentatives
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact cap arrays chosen in a prescribed endpoint room. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- The charge catalogue and array count are fixed before the physical
endpoint room. The returned anchors are actual placements inside that
room, with the requested clearance; no independent clear room is chosen. -/
theorem exists_uniform_outerCapArrays_in_room (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ K : ℕ, ∀ {ι : Type*} (B : HalfOpenLatticeBox 3) (I : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      I.card ≤ N → (∀ p ∈ I, (H p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) →
      let V := B.finsetCells \ I.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (deleteAxisPalette P movie) V = 0 →
      ∀ (scale gap height : ℕ) (O : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale gap K : ℤ) ≤ O.upper j - O.lower j) →
      O.finsetCells ⊆ V →
      ∃ k ≤ K, ∃ a : Fin k → Atom P,
        let T := Finset.univ.biUnion (fun j => (arrayFootprint movie (a j) scale).finsetCells)
        (∀ j, (a j).height = height) ∧
        (∀ j t, O.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ O.upper t) ∧
        Pairwise (fun j k => (arrayFootprint movie (a j) scale).SeparatedBy
          (arrayFootprint movie (a k) scale) (gap : ℤ)) ∧
        T ⊆ O.finsetCells ∧ T ⊆ V ∧ FiniteRegionTiling (deleteAxisPalette P movie) T ∧
        finiteRegionCharge (periodPalette M) T = finiteRegionCharge (periodPalette M) V ∧
        finiteRegionCharge (periodPalette M) (V \ T) = 0 := by
  classical
  let alphabet := boxChargeCatalogueThree (periodPalette M) (M : ℕ)
  let sums := boundedChargeSumCatalogue alphabet N
  let catalogue := (alphabet.product sums).image (fun p => p.1 - p.2)
  obtain ⟨K, placement⟩ := exists_uniform_footprintCatalogue_placement M movie hM catalogue
  refine ⟨K, ?_⟩
  intro ι B I H hCount hNested hDisj V hZero scale gap height O hPhase hWide hO
  let e := I.equivFin.symm
  let old := I.biUnion fun p => (H p).finsetCells
  let ordered (j : Fin I.card) := H (e j).val
  have hOrder : Finset.univ.biUnion (fun j => (ordered j).finsetCells) = old := by
    ext u
    constructor
    · intro hu
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨(e j).val, (e j).property, hj⟩
    · intro hu
      obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by
        simpa only [ordered, Equiv.apply_symm_apply] using hu⟩
  have hOrdered : (Set.univ : Set (Fin I.card)).PairwiseDisjoint (fun j => (ordered j).finsetCells) := by
    intro j _ k _ hn
    exact hDisj (e j).property (e k).property (fun he => hn (e.injective (Subtype.ext he)))
  have hOld : finiteRegionCharge (periodPalette M) old ∈ sums := by
    rw [← hOrder]
    exact (periodPalette_twoAxisCondition M).boxUnion_charge_mem_boundedCatalogue_three M M.pos
      (periodPalette_side_dvd M) hCount ordered hOrdered
  have hB : finiteRegionCharge (periodPalette M) B.finsetCells ∈ alphabet :=
    (periodPalette_twoAxisCondition M).latticeBoxCharge_mem_catalogue_three M M.pos (periodPalette_side_dvd M) B
  have hSub : old ⊆ B.finsetCells := Finset.biUnion_subset.mpr fun p hp => (hNested p hp).finsetCells_subset
  have hV : finiteRegionCharge (periodPalette M) V ∈ catalogue := by
    change finiteRegionCharge (periodPalette M) (B.finsetCells \ old) ∈ catalogue
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub]
    exact Finset.mem_image.mpr ⟨(finiteRegionCharge (periodPalette M) B.finsetCells,
      finiteRegionCharge (periodPalette M) old), Finset.mem_product.mpr ⟨hB, hOld⟩, rfl⟩
  obtain ⟨k, hk, a, hHeight, hMargin, hSep, hTile, hCharge⟩ := placement _ hV
    (periodCharge_mem_footprintIdeal_of_projected_zero M movie V hZero) scale gap height O hPhase hWide
  have hInside (j : Fin k) (t : Fin 3) :
      O.lower t ≤ (arrayFootprint movie (a j) scale).lower t ∧
        (arrayFootprint movie (a j) scale).upper t ≤ O.upper t := by
    have hh := hMargin j t
    have hg := Int.natCast_nonneg gap
    omega
  have hT : (Finset.univ.biUnion fun j => (arrayFootprint movie (a j) scale).finsetCells) ⊆ O.finsetCells := by
    apply Finset.biUnion_subset.mpr
    intro j _ u hu
    exact (O.mem_finsetCells_iff u).mpr fun t =>
      ⟨(hInside j t).1.trans (((arrayFootprint movie (a j) scale).mem_finsetCells_iff u).mp hu t).1,
        (((arrayFootprint movie (a j) scale).mem_finsetCells_iff u).mp hu t).2.trans_le (hInside j t).2⟩
  exact ⟨k, hk, a, hHeight, hMargin, hSep, hT, hT.trans hO, hTile, hCharge,
    networkOutput_complement_charge_zero M movie a hO hInside hCharge⟩







namespace ArrayBoundary





end ArrayBoundary

end ContinuousRectangleTilings.ProjectedArray


