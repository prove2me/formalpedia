-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_positiveParallelArrayStrip_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:58:02.920412+00:00
-- url     : https://prove2.me/submissions/0ce6dacb-c718-4590-adac-f27572ec7e75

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
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_8f.hex_79.Def_RectangleTilingsWaitingArrayRooms
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Theorems.hex_5f.hex_45.Thm_ContinuousRectangleTilings_ProjectedArray_TwoAxisCondition_exists_periodicRoom_arrayUpdates_four
import Theorems.hex_48.hex_ba.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_exists_of_placed
import Theorems.hex_bd.hex_ed.Thm_ContinuousRectangleTilings_ProjectedArray_exists_positivePrescribedNeutralArrayBirth_four

/-! Reverse a positive literal array stage without moving any base anchor. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary



theorem timeReverse_height_of_mem (A : ArrayBoundary P movie scale) (height : ℕ)
    {p : ArrayCarrier P} (hp : p ∈ A.carriers) : (A.timeReverse height).height p = height - A.height p := by
  classical
  simp [timeReverse, hp]



theorem Fits.timeReverse {A : ArrayBoundary P movie scale} {height : ℕ} (hA : A.Fits base height) :
    (A.timeReverse height).Fits base height := by
  intro p hp
  change p ∈ A.carriers at hp
  refine ⟨?_, (hA p hp).2⟩
  rw [A.timeReverse_height_of_mem height hp]
  exact Nat.sub_le _ _

theorem timeReverse_below (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    (A.timeReverse height).below start = reflectRegion movie (start + start + (height : ℤ)) (A.above start height) := by
  unfold ArrayBoundary.below ArrayBoundary.above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [reflectRegion_movie_extruded]
  have hEnd : start + start + (height : ℤ) - (start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ)) = start := by
    rw [Nat.cast_sub (hFit p hp)]
    ring
  change extrudedRegion movie start ((A.timeReverse height).height p) _ =
    extrudedRegion movie (start + start + (height : ℤ) -
      (start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ))) (height - A.height p) _
  rw [A.timeReverse_height_of_mem height hp, hEnd]
  rfl

theorem timeReverse_above (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    (A.timeReverse height).above start height = reflectRegion movie (start + start + (height : ℤ)) (A.below start) := by
  unfold ArrayBoundary.below ArrayBoundary.above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [reflectRegion_movie_extruded]
  have hEnd : start + ((height - A.height p : ℕ) : ℤ) =
      start + start + (height : ℤ) - (start + (A.height p : ℤ)) := by
    rw [Nat.cast_sub (hFit p hp)]
    ring
  change extrudedRegion movie (start + ((A.timeReverse height).height p : ℤ))
      (height - (A.timeReverse height).height p) _ =
    extrudedRegion movie (start + start + (height : ℤ) - (start + (A.height p : ℤ))) (A.height p) _
  rw [A.timeReverse_height_of_mem height hp, Nat.sub_sub_self (hFit p hp), hEnd]
  rfl

end ArrayBoundary

namespace PositiveArrayStage

/-- Running a positively tiled array stage backward complements each
height and preserves every literal base anchor. -/
theorem timeReverse {A B : ArrayBoundary P movie scale} {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base A B reserve start height) :
    PositiveArrayStage base (B.timeReverse height) (A.timeReverse height)
      (reflectRegion movie (start + start + (height : ℤ)) reserve) start height := by
  let c := start + start + (height : ℤ)
  have hBase : reflectRegion movie c (extrudedRegion movie start height base) =
      extrudedRegion movie start height base := by
    rw [reflectRegion_movie_extruded]
    congr 1
    dsimp [c]
    ring
  have hA := A.timeReverse_above start height (fun p hp => (h.inputFits p hp).1)
  have hB := B.timeReverse_below start height (fun p hp => (h.outputFits p hp).1)
  change (A.timeReverse height).above start height = reflectRegion movie c (A.below start) at hA
  change (B.timeReverse height).below start = reflectRegion movie c (B.above start height) at hB
  refine ⟨h.outputFits.timeReverse, h.inputFits.timeReverse, ?_, ?_, ?_, ?_⟩
  · rw [← hBase]
    exact reflectRegion_subset movie c h.reserveSubset
  · rw [hA, hB]
    exact reflectRegion_disjoint movie c h.boundaryDisjoint.symm
  · rw [hA, hB, ← reflectRegion_union, Finset.union_comm]
    exact reflectRegion_disjoint movie c h.reserveDisjoint
  · have ht := h.positive.reflect movie c
    rw [reflectRegion_sdiff, hBase, reflectRegion_union, reflectRegion_union, ← hA, ← hB] at ht
    rwa [Finset.union_comm ((A.timeReverse height).above start height)] at ht

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Place a neutral birth or death between the literal array boundaries. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem neutral_row_of_footprintCharge_zero {n k : ℕ} (M : ℕ+) (a : Fin n → Atom P)
    (hHeight : ∀ j, (a j).height = k)
    (hZero : ∑ j, footprintCharge M movie (a j) = 0) :
    inventoryCharge M movie (indexedArrayInventory a) = 0 := by
  change (((Finset.univ : Finset (Fin n)).val.map a).map (atomCharge M movie)).sum = 0
  rw [Multiset.map_map]
  change ∑ j, atomCharge M movie (a j) = 0
  simp only [atomCharge, hHeight, ← Finset.sum_mul, ← map_sum, hZero, map_zero, zero_mul]

/-- A prescribed neutral birth carries the exact chosen arrays and
the actual top outlets into the interface used by the movie. -/
theorem positiveArrayBirthStage_of_prescribed {M : ℕ+} {upper bound n k height : ℕ}
    (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ)
    (R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (height : ℤ))
      (B.finsetCells \ arrayRowBase movie scale a))
    (hScale : 0 < scale) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height)
    (hInside : ∀ j, (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
      (arrayFootprint movie (a q) scale).finsetCells)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells \
      (arrayOutputTail Finset.univ movie scale start height a ∪ R.region))) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = n ∧
      (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧
        A.atom ((a j).tile, (a j).anchor) = a j) ∧
      (∀ p ∈ A.carriers, A.height p = k) ∧
      PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start height := by
  classical
  obtain ⟨A, hCard, hAtom, _, hTail, hRead⟩ :=
    ArrayBoundary.exists_of_placed (movie := movie) (Finset.univ : Finset (Fin n)) a hScale (fun {_} _ {_} _ hd => hPair hd)
  have hFit : A.Fits B.finsetCells height := by
    intro p hp
    obtain ⟨q, _, hEq⟩ := hRead p hp
    exact ⟨(congrArg Atom.height hEq).trans_le ((hHeight q).trans_le hk), by simpa only [hEq] using hInside q⟩
  have hPort : R.region ⊆ extrudedRegion movie start height (B.finsetCells \ arrayRowBase movie scale a) := by
    intro u hu
    have hm := R.contained hu
    change u ∈ extrudedRegion movie (start + (k : ℤ))
      (start + (height : ℤ) - (start + (k : ℤ))).toNat _ at hm
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hk, Int.toNat_natCast] at hm
    have h := (mem_extrudedRegion _ _ _ _ _).mp hm
    have hK : (k : ℤ) ≤ height := by exact_mod_cast hk
    refine (mem_extrudedRegion _ _ _ _ _).mpr ⟨?_, ?_, h.2.2⟩
    · have := h.1
      omega
    · have hh := h.2.1
      rw [Nat.cast_sub hk] at hh
      omega
  have hPortSub : R.region ⊆ extrudedRegion movie start height B.finsetCells := by
    intro u hu
    obtain ⟨hlo, hhi, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp (hPort hu)
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, (Finset.mem_sdiff.mp hx).1⟩
  have hDis : Disjoint R.region (A.above start height) := by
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

end ContinuousRectangleTilings.ProjectedArray

end

/-! Exact zero-phase interfaces and the three-stage array movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary

theorem below_eq_empty_of_height_zero (A : ArrayBoundary P movie scale) (start : ℤ)
    (hZero : ∀ p ∈ A.carriers, A.height p = 0) : A.below start = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  have h := (mem_extrudedRegion _ _ _ _ _).mp hu
  have hl := h.1
  have hh : u movie < start + (A.height p : ℤ) := h.2.1
  rw [hZero p hp] at hh
  omega



end ArrayBoundary

namespace PositiveArrayStage



theorem emptyInput_of_zeroHeight {A B : ArrayBoundary P movie scale} {R : Finset (Site 4)}
    {start : ℤ} {H : ℕ} (h : PositiveArrayStage base A B R start H)
    (hZero : ∀ p ∈ A.carriers, A.height p = 0) :
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) B R start H := by
  refine h.changeBoundaries (by simp [ArrayBoundary.Fits, ArrayBoundary.empty]) h.outputFits ?_ rfl
  rw [A.below_eq_empty_of_height_zero start hZero]
  simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]





end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Positive prescribed neutral rows in either movie direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- A row with zero footprint charge can be born or consumed at any
sufficiently interior literal height. The same placed base anchors work
in both orientations, and the actual emitted prisms remain available. -/
theorem exists_positivePrescribedNeutralArrayRowStages_four
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room bound : ℕ, 0 < gap ∧
    ∀ {n : ℕ}, n ≤ maxCount → ∀ (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3)
      (start : ℤ) (k H : ℕ),
      (∑ j, footprintCharge M movie (a j)) = 0 →
      pad ≤ k → k + pad ≤ H → (M : ℕ) ∣ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ j t, B.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
        (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ B.upper t) →
      (Pairwise fun j t => (arrayFootprint movie (a j) scale).SeparatedBy
        (arrayFootprint movie (a t) scale) (gap : ℤ)) →
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ))
          (B.finsetCells \ arrayRowBase movie scale a),
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start H) ∧
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + ((H - k : ℕ) : ℤ)) (start + (H : ℤ))
          (B.finsetCells \ arrayRowBase movie scale a),
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells A (ArrayBoundary.empty P movie scale)
          (reflectRegion movie (start + start + (H : ℤ)) R.region) start H) := by
  obtain ⟨lower, upper, minScale, hL, hU, hMin, build⟩ :=
    exists_positivePrescribedNeutralArrayBirth_four hP M movie hM
  let pad := max lower upper
  refine ⟨pad, upper, minScale, hL.trans_le (le_max_left _ _), hU, hMin, ?_⟩
  intro scale hScale hPScale maxCount
  obtain ⟨gap, room, bound, hGap, build⟩ := build scale hScale hPScale maxCount
  refine ⟨gap, room, bound, hGap, ?_⟩
  intro n hn a B start k H hCharge hLo hHi hPeriod hRoom hBPeriod hInside hApart
  let input (q : ℕ) (j : Fin n) := { a j with height := q }
  have hInterior (j : Fin n) : (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells := by
    intro u hu
    have h := ((arrayFootprint movie (a j) scale).mem_finsetCells_iff u).mp hu
    apply (B.mem_finsetCells_iff u).mpr
    intro t
    have hb := hInside j t
    have hg := Int.natCast_nonneg gap
    exact ⟨by have := (h t).1; omega, by have := (h t).2; omega⟩
  have birth (q : ℕ) (hFront : lower ≤ q) (hRear : q + upper ≤ H) :
      ∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + (q : ℤ)) (start + (H : ℤ))
          (B.finsetCells \ arrayRowBase movie scale a),
        A.carriers.card = n ∧ (∀ p ∈ A.carriers, A.height p = q) ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = q) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start H := by
    have hc := neutral_row_of_footprintCharge_zero (movie := movie) M (input q) (fun _ => rfl) hCharge
    obtain ⟨R, hTile⟩ := build hn (input q) B start q H (fun _ => rfl) hc hFront hRear hPeriod hRoom hBPeriod
      hInside hApart
    have hDis : Pairwise fun p t : Fin n => Disjoint (arrayFootprint movie (input q p) scale).finsetCells
        (arrayFootprint movie (input q t) scale).finsetCells := by
      intro p r he
      exact (hApart he).disjoint_finsetCells (Int.natCast_nonneg _)
    obtain ⟨A, hCard, hMem, hHeight, hStage⟩ := positiveArrayBirthStage_of_prescribed (input q) B start R
      (hMin.trans_le hScale) (fun _ => rfl) (by omega) hInterior hDis hTile
    exact ⟨A, R, hCard, hHeight, fun j => ⟨(hMem j).1, hHeight _ (hMem j).1⟩, hStage⟩
  have hpL : lower ≤ pad := le_max_left _ _
  have hpU : upper ≤ pad := le_max_right _ _
  obtain ⟨A, R, hCount, _, hAtoms, hStage⟩ := birth k (hpL.trans hLo) (by omega)
  refine ⟨⟨A, R, hCount, hAtoms, hStage⟩, ?_⟩
  obtain ⟨D, S, hCountD, _, hAtomsD, hStageD⟩ := birth (H - k) (by omega) (by omega)
  refine ⟨D.timeReverse H, S, hCountD, ?_, ?_⟩
  · intro j
    have h := hAtomsD j
    refine ⟨h.1, ?_⟩
    rw [D.timeReverse_height_of_mem H h.1, h.2, Nat.sub_sub_self (by omega)]
  · simpa only [ArrayBoundary.timeReverse_empty] using hStageD.timeReverse

end ContinuousRectangleTilings.ProjectedArray

end

/-! Phase compatibility of the literal array keys at a movie cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem carriers_eq_image_of_indexed {ι : Type*} (A : ArrayBoundary P movie scale)
    (I : Finset ι) (a : ι → ArrayCarrier P)
    (hCard : A.carriers.card = I.card)
    (hInjective : Set.InjOn a (I : Set ι))
    (hRead : ∀ j ∈ I, a j ∈ A.carriers) :
    A.carriers = I.image a := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact hRead j hj
  · exact le_of_eq (hCard.trans (Finset.card_image_of_injOn hInjective).symm)



end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

end

/-! Preserve the exact waiting arrays during a parallel neutral stage. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



/-- A waiting room has the same indexed arrays on both interfaces. The
room's side lengths and movie height supply the period tiling of the
whole physical background around the placed footprints. -/
theorem TwoAxisCondition.exists_periodicWaitingArrayRoom_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ scale : ℕ, minimum ≤ scale →
    ∀ maxCount : ℕ, ∃ gap room : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (H : ℕ),
      I.card ≤ maxCount →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (M : ℕ) ∣ H →
      (∀ p ∈ I, (a p).height ≤ H) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      ∃ A : ArrayBoundary P movie scale,
        A.carriers.card = I.card ∧
        (∀ p ∈ I, ((a p).tile, (a p).anchor) ∈ A.carriers ∧ A.atom ((a p).tile, (a p).anchor) = a p) ∧
        (∀ p ∈ A.carriers, ∃ j ∈ I, A.atom p = a j) ∧
        PositiveArrayStage B.finsetCells A A ∅ start H := by
  obtain ⟨D, hD, make⟩ := exists_periodicRoom_arrayUpdates_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, make⟩ := make M hM hDM
  refine ⟨minimum, hMinimum, fun scale hs maxCount => ?_⟩
  obtain ⟨gap, room, make⟩ := make scale hs maxCount
  refine ⟨gap, room, ?_⟩
  intro ι I a B start H hCount hRoom hB hH hHeights hInside hSep
  have hDisj : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells) :=
    fun {_} hp {_} hq hne => (hSep hp hq hne).disjoint_finsetCells (Int.natCast_nonneg _)
  obtain ⟨A, hCard, hInput, _, _, hRead⟩ := ArrayBoundary.exists_of_placed I a (hMinimum.trans_le hs) hDisj
  refine ⟨A, hCard, hInput, hRead, ?_⟩
  have hGap (p : ArrayCarrier P) (hp : p ∈ A.carriers) (j : Fin 3) :
      B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
        (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j := by
    obtain ⟨q, hq, he⟩ := hRead p hp
    rw [he]
    exact hInside q hq j
  have hSpread : (A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj, h1⟩ := hRead p hp
    obtain ⟨k, hk, h2⟩ := hRead q hq
    have hjk : j ≠ k := by
      intro h
      subst k
      have he := h1.trans h2.symm
      exact hn (Prod.ext (congrArg Atom.tile he) (congrArg Atom.anchor he))
    change (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)
    rw [h1, h2]
    exact hSep hj hk hjk
  have hHeight (p : ArrayCarrier P) (hp : p ∈ A.carriers) : A.height p + 0 ≤ H := by
    obtain ⟨j, hj, he⟩ := hRead p hp
    simpa only [Nat.add_zero] using (congrArg Atom.height he).trans_le (hHeights j hj)
  have hs := make B A (fun _ => 0) start H hRoom hB (hCard.trans_le hCount) hGap hSpread hH hHeight
    (fun _ _ => dvd_zero _)
  simpa only [ArrayBoundary.upwardBy_zero] using hs

end ContinuousRectangleTilings.ProjectedArray

end

/-! Compile an indexed collection of actual arrays in its neutral strip. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- The prescribed-row compiler also applies to any actual index subset.
All exported prisms and carrier keys remain readable with their original
indices. -/
theorem exists_positiveIndexedNeutralArrayRowStages_four
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room bound : ℕ, 0 < gap ∧
    ∀ {ι : Type} (I : Finset ι), I.card ≤ maxCount →
    ∀ (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (k H : ℕ),
      (∑ j ∈ I, footprintCharge M movie (a j)) = 0 →
      pad ≤ k → k + pad ≤ H → (M : ℕ) ∣ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ j ∈ I, ∀ t, B.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
        (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ B.upper t) →
      ((I : Set ι).Pairwise fun j t => (arrayFootprint movie (a j) scale).SeparatedBy
        (arrayFootprint movie (a t) scale) (gap : ℤ)) →
      let e : Fin I.card ≃ ↥I := I.equivFin.symm
      let portsBase := B.finsetCells \ arrayRowBase movie scale (fun j => a (e j).val)
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ)) portsBase,
        A.carriers.card = I.card ∧
        (∀ j ∈ I, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start H) ∧
      (∃ A : ArrayBoundary P movie scale,
        ∃ R : GroupedArrayTopExports P M movie upper bound (start + ((H - k : ℕ) : ℤ))
          (start + (H : ℤ)) portsBase,
        A.carriers.card = I.card ∧
        (∀ j ∈ I, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.height ((a j).tile, (a j).anchor) = k) ∧
        PositiveArrayStage B.finsetCells A (ArrayBoundary.empty P movie scale)
          (reflectRegion movie (start + start + (H : ℤ)) R.region) start H) := by
  classical
  obtain ⟨pad, upper, minScale, hPad, hUpper, hMin, build⟩ :=
    exists_positivePrescribedNeutralArrayRowStages_four hP M movie hM
  refine ⟨pad, upper, minScale, hPad, hUpper, hMin, ?_⟩
  intro scale hScale hPhase maxCount
  obtain ⟨gap, room, bound, hGap, build⟩ := build scale hScale hPhase maxCount
  refine ⟨gap, room, bound, hGap, ?_⟩
  intro ι I hCount a B start k H hCharge hK hH hPeriod hRoom hSides hMargins hDis e portsBase
  let b (j : Fin I.card) := a (e j).val
  have hBCharge : (∑ j, footprintCharge M movie (b j)) = 0 := by
    change (∑ j, footprintCharge M movie (a (e j).val)) = 0
    rw [e.sum_comp (fun s : ↥I => footprintCharge M movie (a s.val))]
    exact (Finset.sum_attach I _).trans hCharge
  have hSep : Pairwise (fun j t => (arrayFootprint movie (b j) scale).SeparatedBy
      (arrayFootprint movie (b t) scale) (gap : ℤ)) := by
    intro j t he
    exact hDis (e j).property (e t).property (fun ht => he (e.injective (Subtype.ext ht)))
  obtain ⟨⟨A, R, hA, hReadA, hStageA⟩, ⟨D, S, hD, hReadD, hStageD⟩⟩ :=
    build hCount b B start k H hBCharge hK hH hPeriod hRoom hSides (fun j => hMargins _ (e j).property) hSep
  refine ⟨⟨A, R, hA, ?_, hStageA⟩, ⟨D, S, hD, ?_, hStageD⟩⟩
  · intro j hj
    simpa only [b, Equiv.apply_symm_apply] using hReadA (e.symm ⟨j, hj⟩)
  · intro j hj
    simpa only [b, Equiv.apply_symm_apply] using hReadD (e.symm ⟨j, hj⟩)

end ContinuousRectangleTilings.ProjectedArray

end

/-! Compile the waiting and neutral birth strips with one set of constants. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem exists_positiveParallelArrayStrip_four_p2mProof_e6cff2261182
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room bound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3)
      (mode : Option ℕ) (start : ℤ) (H : ℕ),
      I.card ≤ maxCount →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (M : ℕ) ∣ H →
      (∀ p ∈ I, mode.getD (a p).height ≤ H) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      (∀ k, mode = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
        (∑ p ∈ I, footprintCharge M movie (a p)) = 0) →
      let key := fun p => ((a p).tile, (a p).anchor)
      Set.InjOn key (I : Set ι) →
      ∃ A B' : ArrayBoundary P movie scale, ∃ ports : Finset (Site 4),
        A.carriers = (if mode.isSome then ∅ else I.image key) ∧
        B'.carriers = I.image key ∧
        (∀ p ∈ I, mode = none → A.height (key p) = (a p).height) ∧
        (∀ p ∈ I, B'.height (key p) = mode.getD (a p).height) ∧
        PositiveArrayStage B.finsetCells A B' ports start H ∧
        (ports = ∅ ∨ ∃ k : ℕ, mode = some k ∧ 0 < k ∧
          ∃ R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ))
            (B.finsetCells \ arrayRowBase movie scale (fun j => a (I.equivFin.symm j).val)), ports = R.region) := by
  classical
  obtain ⟨D, hD, wait⟩ := TwoAxisCondition.exists_periodicWaitingArrayRoom_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨mWait, hmWait, wait⟩ := wait M hM hDM
  obtain ⟨pad, upper, mBirth, hPad, hu, hmBirth, birth⟩ :=
    exists_positiveIndexedNeutralArrayRowStages_four hP M movie hM
  let minimum := max mWait mBirth
  refine ⟨pad, upper, minimum, hPad, hu, hmWait.trans_le (le_max_left _ _), ?_⟩
  intro scale hs hPhase maxCount
  obtain ⟨gWait, rWait, wait⟩ := wait scale ((le_max_left _ _).trans hs) maxCount
  obtain ⟨gBirth, rBirth, bound, _, birth⟩ := birth scale ((le_max_right _ _).trans hs) hPhase maxCount
  let gap := max gWait gBirth
  let room := max rWait rBirth
  refine ⟨gap, room, bound, ?_⟩
  intro ι I a B mode start H hCount hRoom hPeriodic hH hFit hLocation hSeparate hNeutral key hInjective
  have smallLocation (g : ℕ) (hg : g ≤ gap) (p : ι) (hp : p ∈ I) (j : Fin 3) :
      B.lower j + (g : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (g : ℤ) ≤ B.upper j := by
    have h := hLocation p hp j
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    omega
  have smallSeparation (g : ℕ) (hg : g ≤ gap) :
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (g : ℤ)) := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := hSeparate hp hq hne
    have hg' : (g : ℤ) ≤ gap := Int.ofNat_le.mpr hg
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  have hWaitWidth (j : Fin 3) : (rWait : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom j)
  have hBirthWidth (j : Fin 3) : (rBirth : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans (hRoom j)
  cases mode with
  | none =>
    obtain ⟨A, hCard, hAtoms, _, hStage⟩ := wait I a B start H hCount hWaitWidth hPeriodic hH hFit
      (smallLocation _ (le_max_left _ _)) (smallSeparation _ (le_max_left _ _))
    have hKeys := A.carriers_eq_image_of_indexed I key hCard hInjective (fun p hp => (hAtoms p hp).1)
    have hh (p : ι) (hp : p ∈ I) : A.height (key p) = (a p).height :=
      congrArg Atom.height (hAtoms p hp).2
    exact ⟨A, A, ∅, hKeys, hKeys, fun p hp _ => hh p hp, hh, hStage, Or.inl rfl⟩
  | some k =>
    by_cases hz : k = 0
    · subst k
      let c (p : ι) := { a p with height := 0 }
      obtain ⟨A, hCard, hAtoms, hRead, hStage⟩ := wait I c B start H hCount hWaitWidth hPeriodic hH
        (fun _ _ => Nat.zero_le _) (smallLocation _ (le_max_left _ _)) (smallSeparation _ (le_max_left _ _))
      have hAll : ∀ p ∈ A.carriers, A.height p = 0 := by
        intro p hp
        obtain ⟨j, _, he⟩ := hRead p hp
        exact congrArg Atom.height he
      have hKeys := A.carriers_eq_image_of_indexed I key hCard hInjective (fun p hp => (hAtoms p hp).1)
      exact ⟨ArrayBoundary.empty P movie scale, A, ∅, rfl, hKeys, by simp, fun p hp => hAll _ (hAtoms p hp).1,
        hStage.emptyInput_of_zeroHeight hAll, Or.inl rfl⟩
    · have hk := Nat.pos_of_ne_zero hz
      obtain ⟨hLower, hHigher, hQ⟩ := hNeutral k rfl hk
      obtain ⟨⟨A, R, hCard, hAtoms, hStage⟩, _⟩ := birth I hCount a B start k H hQ hLower hHigher hH
        hBirthWidth hPeriodic (smallLocation _ (le_max_right _ _)) (smallSeparation _ (le_max_right _ _))
      have hKeys := A.carriers_eq_image_of_indexed I key hCard hInjective (fun p hp => (hAtoms p hp).1)
      exact ⟨ArrayBoundary.empty P movie scale, A, R.region, rfl, hKeys, by simp,
        fun p hp => (hAtoms p hp).2, hStage, Or.inr ⟨k, rfl, hk, R, rfl⟩⟩

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_positiveParallelArrayStrip_four_p2mProof_e6cff2261182 := @ContinuousRectangleTilings.ProjectedArray.exists_positiveParallelArrayStrip_four_p2mProof_e6cff2261182
