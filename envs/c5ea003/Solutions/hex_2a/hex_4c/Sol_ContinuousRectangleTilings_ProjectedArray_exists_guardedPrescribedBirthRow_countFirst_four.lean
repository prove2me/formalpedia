-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_guardedPrescribedBirthRow_countFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:54:59.523253+00:00
-- url     : https://prove2.me/submissions/4e0405cd-2e94-4789-9911-fedfd3f96ba2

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_50.hex_d0.Def_RectangleTilingsFlexibleCapCollarPrimitives
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_87.hex_01.Def_RectangleTilingsCountedTrackShoulders
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_52.hex_f7.Def_RectangleTilingsNetworkPeriodNeutral
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_1b.hex_38.Def_RectangleTilingsPositiveInventory
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Theorems.hex_48.hex_ba.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_exists_of_placed
import Theorems.hex_8d.hex_03.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_guardedNeutralRowTail_countFirst_four

/-!
# Positive sequences of original array updates

Use the tile-spaced phase row to reverse each individual height update.
A zero polynomial inventory is neutral separately at every positive
height, as seen by consecutive coefficient differences.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}





















private theorem coeff_geometricFactor_X {A : Type*} [CommRing A] (n k : ℕ) :
    (geometricFactor (Polynomial.X : Polynomial A) n).coeff k = if k < n then 1 else 0 := by
  unfold geometricFactor
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem atomCharge_coeff (M : ℕ+) (i : Fin 4) (a : Atom P) (k : ℕ) :
    (atomCharge M i a).coeff k = if k < a.height then footprintCharge M i a else 0 := by
  unfold atomCharge
  rw [Polynomial.coeff_C_mul, coeff_geometricFactor_X]
  by_cases hk : k < a.height <;> simp [hk]

theorem inventoryCharge_coeff (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ) :
    (inventoryCharge M i s).coeff k =
      (s.map (fun a => if k < a.height then footprintCharge M i a else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, map_add, Polynomial.coeff_add, ih]
    simp only [inventoryCharge, multisetInventoryCharge_singleton, atomCharge_coeff,
      Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]





end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- One threshold works for all transport and unrestricted base axes.
The literal prefix height need only exceed the threshold. -/
theorem TwoAxisCondition.exists_networkPrefixPrism_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (free : Fin 3) (B : HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (C : ℤ) ≤ B.upper free - B.lower free →
      (∀ j, B.lower j ≤ B.upper j) →
      (∀ j ≠ free, (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P (extrudedRegion i start front B.finsetCells) := by
  classical
  have hLocal (s : Fin 4 × Fin 3) := hP.exists_twoAxisBandTiling_threshold
    (i := s.1) (j := s.1.succAbove s.2) (Fin.succAbove_ne _ _).symm
  choose cut hFill using hLocal
  let C := (Finset.univ.sup cut) + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM i free B start front hFront hFree hB hPeriodic
  have hc : cut (i, free) ≤ C :=
    (Finset.le_sup (f := cut) (Finset.mem_univ (i, free))).trans (Nat.le_add_right _ _)
  rw [extrudedRegion_box]
  apply hFill (i, free) (extrudedBox i start front B)
  · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.ofNat_le.mpr (hc.trans hFront)
  · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      (Int.ofNat_le.mpr hc).trans hFree
  · exact extrudedBox_ordered i start front B hB
  · intro R hR k hki hkj
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    have hj : j ≠ free := fun h => hkj (congrArg i.succAbove h)
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact (Int.natCast_dvd_natCast.mpr (hM R hR (i.succAbove j))).trans (hPeriodic j hj)

/-- The actual disjoint network and room cells tile positively below
the literal event, even if different cells use different periodic axes. -/
theorem TwoAxisCondition.exists_networkPrefixCells_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (cells : Finset ι) (B : ι → HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (cells : Set ι).PairwiseDisjoint (fun c => (B c).finsetCells) →
      (∀ c ∈ cells, ∀ j, (C : ℤ) ≤ (B c).upper j - (B c).lower j) →
      (∀ c ∈ cells, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B c).upper j - (B c).lower j) →
      FiniteRegionTiling P (extrudedRegion i start front (cells.biUnion fun c => (B c).finsetCells)) := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨C, hC, fun M hM i cells B start front hFront hDisj hWide hPeriod => ?_⟩
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro c hc d hd hcd
    exact extrudedRegion_disjoint i start front (hDisj hc hd hcd)
  · intro c hc
    obtain ⟨free, hFree⟩ := hPeriod c hc
    exact hFill M hM i free (B c) start front hFront (hWide c hc free)
      (fun j => sub_nonneg.mp ((Int.natCast_nonneg C).trans (hWide c hc j))) hFree





















end ContinuousRectangleTilings

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray



namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}











theorem exists_originalPrefix_threshold {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      (U : Finset (Site 3)) (_cert : CohortCoreCover M C U) (i : Fin 4) (start : ℤ) (front : ℕ),
      C ≤ front → FiniteRegionTiling P (extrudedRegion i start front U) := by
  obtain ⟨C, hC, fill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM U cert i start front hf
  rw [← cert.cover]
  exact fill M hM i Finset.univ cert.box start front hf
    (fun _ _ _ _ h => cert.disjoint h) (fun t _ => cert.fat t) (fun t _ => cert.periodic t)

end CohortCoreCover











end ContinuousRectangleTilings

end

/-! Positive replacements of physically placed rows at one literal height. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}







theorem footprintCharge_sum_eq_zero_of_neutral_row {n k : ℕ}
    (M : ℕ+) (i : Fin 4) (a : Fin n → Atom P) (hk : 0 < k)
    (hHeight : ∀ j, (a j).height = k) (hZero : inventoryCharge M i (indexedArrayInventory a) = 0) :
    ∑ j, footprintCharge M i (a j) = 0 := by
  have h := congrArg (fun p : Polynomial (Base M) => p.coeff 0) hZero
  change (inventoryCharge M i (indexedArrayInventory a)).coeff 0 = (0 : Polynomial (Base M)).coeff 0 at h
  rw [inventoryCharge_coeff, Polynomial.coeff_zero] at h
  simpa only [indexedArrayInventory, Multiset.map_map, Function.comp_def, hHeight,
    if_pos hk, Finset.sum] using h

theorem arrayRowBase_periodCharge_eq_zero {n k : ℕ} (M : ℕ+) (i : Fin 4)
    (scale : ℕ) (a : Fin n → Atom P) (hk : 0 < k)
    (hScale : Nat.ModEq (M : ℕ) scale 1) (hHeight : ∀ j, (a j).height = k)
    (hZero : inventoryCharge M i (indexedArrayInventory a) = 0)
    (hDisj : Pairwise fun j t => Disjoint (arrayFootprint i (a j) scale).finsetCells
      (arrayFootprint i (a t) scale).finsetCells) :
    finiteRegionCharge (periodPalette M) (arrayRowBase i scale a) = 0 := by
  calc
    _ = ∑ j, finiteRegionCharge (periodPalette M) (arrayFootprint i (a j) scale).finsetCells := by
      unfold arrayRowBase
      conv_lhs => unfold finiteRegionCharge
      rw [Finset.sum_biUnion (fun _ _ _ _ h => hDisj h)]
      rfl
    _ = 0 := by
      simp_rw [arrayFootprint_charge M i _ scale hScale]
      exact footprintCharge_sum_eq_zero_of_neutral_row M i a hk hHeight hZero



theorem row_literalTail_eq {n k : ℕ} (i : Fin 4) (scale height : ℕ) (start : ℤ)
    (a : Fin n → Atom P) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height) :
    literalTailRegion i (start + (k : ℤ)) (start + (height : ℤ)) (arrayRowBase i scale a) =
      arrayOutputTail Finset.univ i scale start height a := by
  simp only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk,
    Int.toNat_natCast, arrayRowBase, extrudedRegion_biUnion, arrayOutputTail, hHeight]















end ContinuousRectangleTilings.ProjectedArray

end

/-! Prescribed neutral array births with literal outlets from an independently
chosen positive upper filling. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem positiveArrayBirthStage_of_literalPorts {n k height : ℕ}
    (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ)
    (U : Finset (Site 4))
    (hPart : U ⊆ extrudedRegion movie (start + (k : ℤ))
      (height - k) (B.finsetCells \ arrayRowBase movie scale a))
    (hScale : 0 < scale) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height)
    (hInside : ∀ j, (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
      (arrayFootprint movie (a q) scale).finsetCells)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells \
      (arrayOutputTail Finset.univ movie scale start height a ∪ U))) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = n ∧
      (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧
        A.atom ((a j).tile, (a j).anchor) = a j) ∧
      (∀ p ∈ A.carriers, A.height p = k) ∧
      PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start height := by
  classical
  obtain ⟨A, hCard, hAtom, _, hTail, hRead⟩ :=
    ArrayBoundary.exists_of_placed (movie := movie) (Finset.univ : Finset (Fin n)) a hScale (fun {_} _ {_} _ hd => hPair hd)
  have hFit : A.Fits B.finsetCells height := by
    intro p hp
    obtain ⟨q, _, hEq⟩ := hRead p hp
    exact ⟨(congrArg Atom.height hEq).trans_le ((hHeight q).trans_le hk), by simpa only [hEq] using hInside q⟩
  have hPort : U ⊆ extrudedRegion movie start height (B.finsetCells \ arrayRowBase movie scale a) := by
    intro u hu
    have hm := hPart hu
    have h := (mem_extrudedRegion _ _ _ _ _).mp hm
    have hK : (k : ℤ) ≤ height := by exact_mod_cast hk
    refine (mem_extrudedRegion _ _ _ _ _).mpr ⟨?_, ?_, h.2.2⟩
    · have := h.1
      omega
    · have hh := h.2.1
      rw [Nat.cast_sub hk] at hh
      omega
  have hPortSub : U ⊆ extrudedRegion movie start height B.finsetCells := by
    intro u hu
    obtain ⟨hlo, hhi, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp (hPort hu)
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, (Finset.mem_sdiff.mp hx).1⟩
  have hDis : Disjoint U (A.above start height) := by
    rw [hTail start height]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (mem_extrudedRegion _ _ _ _ _).mp (hPort hu)
    obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp h.2.2).2 (Finset.mem_biUnion.mpr
      ⟨j, hj, (mem_extrudedRegion _ _ _ _ _).mp hv |>.2.2⟩)
  have hEmpty : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  refine ⟨A, by simpa using hCard, (fun j => hAtom j (Finset.mem_univ _)), ?_,
    by simp [ArrayBoundary.Fits, ArrayBoundary.empty], hFit, hPortSub, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, _, he⟩ := hRead p hp
    exact (congrArg Atom.height he).trans (hHeight j)
  · rw [hEmpty]
    simp
  · rwa [hEmpty, Finset.empty_union]
  · rw [hEmpty, Finset.empty_union, hTail start height, Finset.union_comm]
    exact hTile


theorem positiveArrayBirthStage_of_extrudedTail {P : Finset (Box 4)} 
    {movie : Fin 4} {scale n k H : ℕ}
    (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ)
    (U : Finset (Site 4))
    (hU : U ⊆ extrudedRegion movie (start + (k : ℤ))
      (H - k) (B.finsetCells \ arrayRowBase movie scale a))
    (hScale : 0 < scale) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ H)
    (hInside : ∀ j, (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
      (arrayFootprint movie (a q) scale).finsetCells)
    (hLower : FiniteRegionTiling P (extrudedRegion movie start k B.finsetCells))
    (hUpper : FiniteRegionTiling P
      (extrudedRegion movie (start + (k : ℤ)) (H - k)
        (B.finsetCells \ arrayRowBase movie scale a) \ U)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = n ∧
      (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.atom ((a j).tile, (a j).anchor) = a j) ∧
      (∀ p ∈ A.carriers, A.height p = k) ∧
      PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start H := by
  let arrays := arrayRowBase movie scale a
  have hArrays : arrays ⊆ B.finsetCells := Finset.biUnion_subset.mpr fun j _ => hInside j
  have hSub := hU
  have hUpper' := hUpper
  have hEmpty (s : ℤ) (len : ℕ) : extrudedRegion movie s len ∅ = ∅ := by
    ext u
    simp [mem_extrudedRegion]
  have hOuter : FiniteRegionTiling P (extrudedRegion movie start (k + (H - k)) (B.finsetCells \ B.finsetCells)) := by
    simpa only [Finset.sdiff_self, hEmpty] using FiniteRegionTiling.empty P
  have hLower' : FiniteRegionTiling P (extrudedRegion movie start k (B.finsetCells \ (∅ : Finset (Site 3)))) := by
    simpa only [Finset.sdiff_empty] using hLower
  have hJoined := networkPrefix_assemble_with_exports movie start k (H - k) B.finsetCells B.finsetCells ∅ arrays U
    (Finset.Subset.refl _) (Finset.empty_subset _) hArrays hSub hOuter hLower' hUpper'
  have hRead : extrudedRegion movie (start + (k : ℤ)) (H - k) arrays =
      arrayOutputTail Finset.univ movie scale start H a := by
    have hh := row_literalTail_eq movie scale H start a hHeight hk
    simpa only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk, Int.toNat_natCast] using hh
  have hWhole : FiniteRegionTiling P (extrudedRegion movie start H B.finsetCells \
      (arrayOutputTail Finset.univ movie scale start H a ∪ U)) := by
    simpa only [Nat.add_sub_of_le hk, hEmpty, Finset.empty_union, hRead] using hJoined
  exact positiveArrayBirthStage_of_literalPorts a B start U hU hScale hHeight hk hInside hPair hWhole

end ContinuousRectangleTilings.ProjectedArray

end

/-! A positive birth row whose literal outward ports clear every live track. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

theorem exists_guardedPrescribedBirthRow_countFirst_four_p2mProof_3595dd5bffc8 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ pad minScale : ℕ, 0 < pad ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound : ℕ, ∃ bound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ {n : ℕ} (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (k H : ℕ),
      n ≤ countBound → (∀ j, (a j).height = k) → inventoryCharge M movie (indexedArrayInventory a) = 0 →
      pad ≤ k → k + pad ≤ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      Pairwise (fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      ∃ A : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) bound true U,
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.atom ((a j).tile, (a j).anchor) = a j) ∧
        (∀ p ∈ A.carriers, A.height p = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start H ∧
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) ∧
        (∀ p, (S.footprint p).finsetCells ⊆ B.finsetCells) := by
  classical
  obtain ⟨lower, hLower, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨C, hC, hFloor, compiler⟩ := hP.exists_guardedNeutralRowTail_countFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨side, rear, hSide, _, compiler⟩ := compiler guard hGuard
  let pad := max lower rear
  refine ⟨pad, side, hLower.trans_le (le_max_left _ _), hSide, ?_⟩
  intro scale hScale hMod maxCount
  obtain ⟨bound, build⟩ := compiler maxCount (scale * (M : ℕ))
  refine ⟨bound, ?_⟩
  intro space
  obtain ⟨gap, room, build⟩ := build space
  refine ⟨gap, max lower room, ?_⟩
  intro n a B start k H hn hHeight hNeutral hk hH hRoom hDiv hMargin hApart
  let F (p : Fin n) := arrayFootprint movie (a p) scale
  have hFat (p : Fin n) (j : Fin 3) : (side : ℤ) ≤ (F p).upper j - (F p).lower j ∧
      (F p).upper j - (F p).lower j ≤ ((scale * (M : ℕ) : ℕ) : ℤ) := by
    change (side : ℤ) ≤ (arrayFootprint movie (a p) scale).upper j - _ ∧ _
    rw [arrayFootprint_width]
    have ht : 1 ≤ (deleteAxisBox movie (a p).tile.val j : ℕ) := (deleteAxisBox movie (a p).tile.val j).pos
    have hM' : (deleteAxisBox movie (a p).tile.val j : ℕ) ≤ (M : ℕ) :=
      Nat.le_of_dvd M.pos (hM (a p).tile.val (a p).tile.property (movie.succAbove j))
    exact ⟨Int.ofNat_le.mpr (hScale.trans (by simpa only [mul_one] using Nat.mul_le_mul_left scale ht)),
      Int.ofNat_le.mpr (Nat.mul_le_mul_left scale hM')⟩
  have hNested (p : Fin n) : (F p).IsNestedIn B := by
    intro j
    have hh := hMargin p j
    have hw := (hFat p j).1
    change B.lower j ≤ (F p).lower j ∧ (F p).lower j ≤ (F p).upper j ∧ (F p).upper j ≤ B.upper j
    have hg : (0 : ℤ) ≤ (gap : ℤ) := Int.natCast_nonneg _
    have hs : (0 : ℤ) ≤ (side : ℤ) := Int.natCast_nonneg _
    change B.lower j + (gap : ℤ) ≤ (F p).lower j ∧ (F p).upper j + (gap : ℤ) ≤ B.upper j at hh
    exact ⟨by omega, by omega, by omega⟩
  have hPair : Pairwise fun p q => Disjoint (F p).finsetCells (F q).finsetCells :=
    fun _ _ h => (hApart h).disjoint_finsetCells (Int.natCast_nonneg _)
  have hArrays : arrayRowBase movie scale a ⊆ B.finsetCells :=
    Finset.biUnion_subset.mpr fun p _ => (hNested p).finsetCells_subset
  have hPeriod := arrayRowBase_periodCharge_eq_zero M movie scale a
    (hLower.trans_le ((le_max_left lower rear).trans hk)) hMod hHeight hNeutral hPair
  have hLow (j : Fin 3) : (lower : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left lower room)).trans (hRoom j)
  have hOrdered (j : Fin 3) : B.lower j ≤ B.upper j := by
    have hh := hLow j
    have hp : (0 : ℤ) ≤ (lower : ℤ) := Int.natCast_nonneg _
    omega
  have hFree : finiteRegionCharge (periodPalette M) (B.finsetCells \ arrayRowBase movie scale a) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hArrays, (B.exists_periodBarTiling M 0 hOrdered (hDiv 0)).charge_eq_zero,
      hPeriod, sub_zero]
  obtain ⟨U, S, hWidth, hGuarded, hClear, hSub, hTile⟩ := build Finset.univ B F movie (start + (k : ℤ)) (H - k)
    (by simpa using hn) (by have h := (le_max_right lower rear); omega)
    (fun j => (Int.ofNat_le.mpr (le_max_right lower room)).trans (hRoom j))
    (fun p _ => hNested p) (fun p _ => hFat p) (fun p _ => hMargin p)
    (fun _ _ _ _ h => hApart h) hFree
  have hKH : k ≤ H := by omega
  let core : CohortCoreCover (M : ℕ) lower B.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => B) (fun _ => hLow)
      (fun _ => ⟨0, fun j _ => hDiv j⟩) (fun t s h => (h (Subsingleton.elim t s)).elim) (by simp)
  obtain ⟨A, hCount, hRead, hHeightA, hStage⟩ := positiveArrayBirthStage_of_extrudedTail a B start U hSub
    (hSide.trans_le hScale) hHeight hKH (fun p => (hNested p).finsetCells_subset) hPair
    (fillLower M hM B.finsetCells core movie start k ((le_max_left lower rear).trans hk)) hTile
  have hFace : start + (k : ℤ) + ((H - k : ℕ) : ℤ) = start + (H : ℤ) := by
    rw [Nat.cast_sub hKH]
    omega
  have hFoot (p : Fin S.count) : (S.footprint p).finsetCells ⊆ B.finsetCells := by
    intro u hu
    have hIn : (movie.insertNth (LiteralMoviePorts.nearMovieLevel (start + (k : ℤ) + ((H - k : ℕ) : ℤ)) true) u : Site 4) ∈ U := by
      rw [← S.cover]
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, (S.footprint_mem_iff p u).mp hu⟩
    have hp := (mem_extrudedRegion _ _ _ _ _).mp (hSub hIn)
    exact (Finset.mem_sdiff.mp (by simpa only [Fin.removeNth_insertNth] using hp.2.2)).1
  have out : ∃ T : LiteralMoviePorts M movie (start + (k : ℤ) + ((H - k : ℕ) : ℤ))
      (C + (M : ℕ)) bound true U,
      (∀ p j, j ≠ T.normal p → (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j ∧
        (T.box p).upper j - (T.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
      Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
      (∀ p q, (T.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
      (∀ p, (T.footprint p).finsetCells ⊆ B.finsetCells) :=
    ⟨S, hWidth, hGuarded, fun p q => hClear p q (Finset.mem_univ _), hFoot⟩
  rw [hFace] at out
  obtain ⟨T, hw, hg, hc, hf⟩ := out
  exact ⟨A, U, T, hCount, hRead, hHeightA, hStage, hw, hg, hc, hf⟩





end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_guardedPrescribedBirthRow_countFirst_four_p2mProof_3595dd5bffc8 := @ContinuousRectangleTilings.ProjectedArray.exists_guardedPrescribedBirthRow_countFirst_four_p2mProof_3595dd5bffc8
