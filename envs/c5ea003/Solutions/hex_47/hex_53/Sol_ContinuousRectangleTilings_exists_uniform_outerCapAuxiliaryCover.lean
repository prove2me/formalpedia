-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_uniform_outerCapAuxiliaryCover
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:55:16.465996+00:00
-- url     : https://prove2.me/submissions/3436d3c5-50ba-4115-9991-58b58921fcd9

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_6a.hex_16.Def_RectangleTilingsBoundedHoleSchedule
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler

/-! A bounded compressed chart including every actual rectangular hole cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

section

variable {V ι : Type} [Fintype V] (B : V → HalfOpenLatticeBox 3)
  (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)





theorem cohortChartCuts_box (v : V) : UsesCuts (cohortChartCuts B old H) (B v) := by
  intro j
  constructor <;> apply Finset.mem_biUnion.mpr <;>
    exact ⟨v, Finset.mem_univ _, Finset.mem_union_left _ (by simp)⟩

theorem cohortChartCuts_hole (v : V) {p : ι} (hp : p ∈ old v) : UsesCuts (cohortChartCuts B old H) (H v p) := by
  intro j
  constructor <;> apply Finset.mem_biUnion.mpr <;>
    exact ⟨v, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)⟩

theorem cohortChartCuts_card_le {N oldCount : ℕ} (hN : Fintype.card V ≤ N)
    (hOld : ∀ t, (old t).card ≤ oldCount) (j : Fin 3) :
    (cohortChartCuts B old H j).card ≤ N * (2 + oldCount * 2) := by
  classical
  have hTwo (x y : ℤ) : ({x, y} : Finset ℤ).card ≤ 2 := Finset.card_insert_le _ _
  unfold cohortChartCuts
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _t : V, (2 + oldCount * 2) := by
      apply Finset.sum_le_sum
      intro t _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add (hTwo _ _)
      calc
        _ ≤ ∑ p ∈ old t, ({(H t p).lower j, (H t p).upper j} : Finset ℤ).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ old t, 2 := Finset.sum_le_sum (fun p _ => hTwo _ _)
        _ = (old t).card * 2 := by simp
        _ ≤ oldCount * 2 := Nat.mul_le_mul_right _ (hOld t)
    _ = Fintype.card V * (2 + oldCount * 2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hN

variable {M : ℕ+} {keep : ℕ} (C : ∀ i, FiniteCutCompression (cohortChartCuts B old H i) M keep)

theorem stretch_compressed_puncturedCells :
    stretchRegion (fun j => (C j).stretch)
      (cohortPuncturedCells (fun v => compressCutBox C (B v)) old (fun v p => compressCutBox C (H v p))) =
        cohortPuncturedCells B old H := by
  let φ := fun j => (C j).stretch
  have hm (j : Fin 3) : StrictMono (φ j) := (C j).mono
  unfold cohortPuncturedCells
  rw [stretchRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro v _
  rw [stretchRegion_sdiff φ hm, stretchRegion_box φ hm,
    stretched_compressCutBox C (B v) (cohortChartCuts_box B old H v),
    stretchRegion_biUnion]
  congr 1
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [stretchRegion_box φ hm, stretched_compressCutBox C (H v p) (cohortChartCuts_hole B old H v hp)]



theorem compressed_puncturedCells_subset_cube {N oldCount : ℕ} (hN : Fintype.card V ≤ N)
    (hOld : ∀ t, (old t).card ≤ oldCount) :
    cohortPuncturedCells (fun v => compressCutBox C (B v)) old (fun v p => compressCutBox C (H v p)) ⊆
      (compressedCohortBoundingCube M keep N oldCount).finsetCells := by
  intro u hu
  obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
  have hp := (Finset.mem_sdiff.mp hu).1
  apply ((compressedCohortBoundingCube M keep N oldCount).mem_finsetCells_iff u).mpr
  intro j
  have hL := (C j).bounded _ (cohortChartCuts_box B old H v j).1
  have hU := (C j).bounded _ (cohortChartCuts_box B old H v j).2
  have hN' : ((cohortChartCuts B old H j).card : ℤ) ≤ (N * (2 + oldCount * 2) : ℕ) := by
    exact_mod_cast cohortChartCuts_card_le B old H hN hOld j
  have hUB : (C j).compressed ((B v).upper j) ≤ (compressedCohortBoundingCube M keep N oldCount).upper j := by
    refine hU.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN' ?_))
    positivity
  have h := ((compressCutBox C (B v)).mem_finsetCells_iff u).mp hp j
  exact ⟨hL.1.trans h.1, h.2.trans_le hUB⟩

end





end ContinuousRectangleTilings

end

/-! Routed compressed cap geometry and a uniform stretched primitive count. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators







section

variable {V ι : Type} [Fintype V] (B : V → HalfOpenLatticeBox 3)
  (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
  {M : ℕ+} {keep : ℕ} (C : ∀ i, FiniteCutCompression (cohortChartCuts B old H i) M keep)

theorem region_charge_compress_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hOrd : ∀ t j, (B t).lower j ≤ (B t).upper j)
    (hNested : ∀ t p, p ∈ old t → (H t p).IsNestedIn (B t))
    (hD : ∀ t, (old t : Set ι).PairwiseDisjoint (fun p => (H t p).finsetCells))
    (hD' : ∀ t, (old t : Set ι).PairwiseDisjoint (fun p => (compressCutBox C (H t p)).finsetCells))
    (t : V) :
    finiteRegionCharge Q ((compressCutBox C (B t)).finsetCells \
      (old t).biUnion (fun p => (compressCutBox C (H t p)).finsetCells)) =
      finiteRegionCharge Q ((B t).finsetCells \ (old t).biUnion (fun p => (H t p).finsetCells)) := by
  have hs : (old t).biUnion (fun p => (H t p).finsetCells) ⊆ (B t).finsetCells := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hNested t p hp).finsetCells_subset hu
  have hs' : (old t).biUnion (fun p => (compressCutBox C (H t p)).finsetCells) ⊆
      (compressCutBox C (B t)).finsetCells := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (compressCutBox_nested C (cohortChartCuts_hole B old H t hp) (cohortChartCuts_box B old H t)
      (hNested t p hp)).finsetCells_subset hu
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hs', finiteRegionCharge_sdiff_of_subset _ _ _ hs,
    finiteRegionCharge_compressCutBox_eq C hQ hM (cohortChartCuts_box B old H t) (hOrd t)]
  apply congrArg (fun x : RectangleChargeRing Q => finiteRegionCharge Q (B t).finsetCells - x)
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion (hD' t), Finset.sum_biUnion (hD t)]
  exact Finset.sum_congr rfl (fun p hp => finiteRegionCharge_compressCutBox_eq C hQ hM
    (cohortChartCuts_hole B old H t hp) (fun j => (hNested t p hp j).2.1))

end





end ContinuousRectangleTilings

end

/-! A uniform auxiliary cover of one literal box with boundary-attached reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

/-- A single outer cap box may have actual boundary contacts. Compress its
finite endpoint set, tile the bounded representative, and stretch each
whole primitive back without changing any literal physical cut. -/
theorem exists_uniform_outerCapAuxiliaryCover_p2mProof_581488198979 (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ countBound oldBound : ℕ,
      ∃ fat margin bound : ℕ, 0 < fat ∧
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (old : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      old.card ≤ countBound → (∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ old, (H p).IsNestedIn B) →
      (∀ p ∈ old, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ old, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (margin : ℤ)) →
      let U := B.finsetCells \ old.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (auxiliaryBarPalette M c d) U = 0 →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound U) := by
  classical
  let Q := auxiliaryBarPalette M c d
  have hQ : TwoAxisCondition Q := auxiliaryBarPalette_twoAxisCondition M c d hcd
  obtain ⟨D, _, fill⟩ := hQ.exists_boundedPhysicalHoleFiller_three
  let factor := (M : ℕ) * (c : ℕ) * (d : ℕ)
  have hFactor : 0 < factor := Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos
  let period : ℕ+ := ⟨factor * (D + 1), Nat.mul_pos hFactor (Nat.succ_pos _)⟩
  have hD : D ≤ (period : ℕ) := by
    have h := Nat.mul_le_mul_right (D + 1) hFactor
    simp only [Nat.one_mul] at h
    exact (Nat.le_succ D).trans h
  have hDiv : (M : ℕ) ∣ (period : ℕ) :=
    ((dvd_mul_right _ (c : ℕ)).trans (dvd_mul_right _ (d : ℕ))).trans (dvd_mul_right _ _)
  have hSides (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (period : ℕ) :=
    (auxiliaryBar_commonPeriod M c d hR j).trans (dvd_mul_right _ _)
  obtain ⟨minimum, hMinimum, fill⟩ := fill period hSides hD
  refine ⟨minimum, hMinimum, fun countBound oldBound => ?_⟩
  obtain ⟨boundary, separation, room, fill⟩ := fill countBound oldBound
  let fat := room + 1
  let margin := max boundary separation
  let keep := fat + margin + oldBound + 1
  let limit := (compressedCohortBoundingCube period keep 1 countBound).finsetCells.card
  refine ⟨fat, margin, limit, Nat.succ_pos _, ?_⟩
  intro ι B old H hCount hFat hNested hSize hBoundary hSeparate U hCharge
  let B₁ (_ : Unit) := B
  let I₁ (_ : Unit) := old
  let H₁ (_ : Unit) := H
  have hKeep : 0 < keep := Nat.succ_pos _
  let C (j : Fin 3) := Classical.choice (exists_finiteCutCompression (cohortChartCuts B₁ I₁ H₁ j) period keep hKeep)
  let A := compressCutBox C B
  let F (p : ι) := compressCutBox C (H p)
  have hBcut : UsesCuts (cohortChartCuts B₁ I₁ H₁) B := cohortChartCuts_box B₁ I₁ H₁ ()
  have hHcut (p : ι) (hp : p ∈ old) : UsesCuts (cohortChartCuts B₁ I₁ H₁) (H p) :=
    cohortChartCuts_hole B₁ I₁ H₁ () hp
  have hB' (j : Fin 3) : (fat : ℤ) ≤ A.upper j - A.lower j :=
    compressCutBox_width_ge C hBcut fat (Int.natCast_nonneg _) (by dsimp only [keep]; omega) j (hFat j)
  have hHN (p : ι) (hp : p ∈ old) : (F p).IsNestedIn A := compressCutBox_nested C (hHcut p hp) hBcut (hNested p hp)
  have hF' (p : ι) (hp : p ∈ old) (j : Fin 3) : (minimum : ℤ) ≤ (F p).upper j - (F p).lower j ∧
      (F p).upper j - (F p).lower j ≤ (oldBound : ℤ) := by
    change (minimum : ℤ) ≤ (compressCutBox C (H p)).upper j - (compressCutBox C (H p)).lower j ∧ _
    rw [compressCutBox_width_eq_of_le C (hHcut p hp) j (hNested p hp j).2.1
      ((hSize p hp j).2.trans (by dsimp only [keep]; omega))]
    exact hSize p hp j
  have hApart : (old : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (margin : ℤ) :=
    fun p hp q hq h => compressCutBox_separated C (hHcut p hp) (hHcut q hq) (Int.natCast_nonneg _)
      (by dsimp only [keep]; omega) (hSeparate hp hq h)
  have hL (p : ι) (hp : p ∈ old) (j : Fin 3) :
      (F p).lower j = A.lower j ∨ (boundary : ℤ) ≤ (F p).lower j - A.lower j := by
    rcases (hBoundary p hp j).1 with he | hb
    · left
      exact congrArg (C j).compressed he
    · right
      have hl := ((C j).distances _ (hBcut j).1 _ (hHcut p hp j).1 (hNested p hp j).1).1
      have hM : boundary ≤ margin := le_max_left _ _
      change _ ≤ (C j).compressed ((H p).lower j) - (C j).compressed (B.lower j)
      dsimp only [keep] at hl
      omega
  have hU (p : ι) (hp : p ∈ old) (j : Fin 3) :
      (F p).upper j = A.upper j ∨ (boundary : ℤ) ≤ A.upper j - (F p).upper j := by
    rcases (hBoundary p hp j).2 with he | hb
    · left
      exact congrArg (C j).compressed he
    · right
      have hu := ((C j).distances _ (hHcut p hp j).2 _ (hBcut j).2 (hNested p hp j).2.2).1
      have hM : boundary ≤ margin := le_max_left _ _
      change _ ≤ (C j).compressed (B.upper j) - (C j).compressed ((H p).upper j)
      dsimp only [keep] at hu
      omega
  have hOrd (j : Fin 3) : B.lower j ≤ B.upper j :=
    sub_nonneg.mp ((Int.natCast_nonneg _).trans (hFat j))
  have hOrdA : A.lower 0 ≤ A.upper 0 := sub_nonneg.mp ((Int.natCast_nonneg _).trans (hB' 0))
  have hGeom : Geometry minimum oldBound boundary (separation : ℤ) (A.lower 0) (depth A)
      (footprint A) old F :=
    geometry_of_ambient A hOrdA minimum oldBound boundary separation old F hHN
      (fun p hp j => (hF' p hp j).1) (fun p hp j => (hF' p hp j).2) hL hU
      (fun _ hp _ hq hn => (hApart hp hq hn).lower_gap (Int.ofNat_le.mpr (le_max_right _ _)))
  have hA' : tailPrismCells (A.lower 0) (depth A) (footprint A).finsetCells = A.finsetCells := by
    rw [tailPrismCells_box, prism_eq A hOrdA]
  have hRegion : finiteRegionCharge Q (A.finsetCells \ old.biUnion (fun p => (F p).finsetCells)) =
      finiteRegionCharge Q U :=
    region_charge_compress_eq B₁ I₁ H₁ C hQ hSides (fun _ => hOrd) (fun _ => hNested)
      (fun _ _ hp _ hq hh => (hSeparate hp hq hh).disjoint_finsetCells (Int.natCast_nonneg _))
      (fun _ _ hp _ hq hh => (hApart hp hq hh).disjoint_finsetCells (Int.natCast_nonneg _)) ()
  have hWidth (j : Fin 2) : (room : ℤ) ≤ (footprint A).upper j - (footprint A).lower j :=
    (Int.ofNat_le.mpr (Nat.le_succ room)).trans (hB' j.succ)
  have hHeight : room ≤ depth A := Int.ofNat_le.mp (by
    rw [depth_cast A hOrdA]
    exact (Int.ofNat_le.mpr (Nat.le_succ room)).trans (hB' 0))
  have hFill := fill (footprint A) old F (A.lower 0) (depth A) hWidth hHeight hCount hGeom
    (by rw [hA', hRegion]; exact hCharge)
  rw [hA'] at hFill
  obtain ⟨tiles, hTiles, hCover⟩ := hFill
  have hBounding : (A.finsetCells \ old.biUnion (fun p => (F p).finsetCells)) ⊆
      (compressedCohortBoundingCube period keep 1 countBound).finsetCells := by
    simpa [cohortPuncturedCells, B₁, I₁, H₁, A, F] using
      compressed_puncturedCells_subset_cube B₁ I₁ H₁ C (N := 1) (by simp) (fun _ => hCount)
  have hMax : tiles.card ≤ limit := finiteTileCount_le_regionCard tiles hTiles (hCover.symm ▸ hBounding)
  let φ := fun j => (C j).stretch
  let cover := AuxiliaryBasePrimitiveCover.stretchAuxiliaryTiles M c d width limit period hc hd hDiv φ
    (fun j => (C j).mono) (fun j => (C j).admissible) tiles hMax hTiles
  have hRebuild : stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells) = U := by
    rw [hCover]
    simpa [cohortPuncturedCells, B₁, I₁, H₁, A, F, U] using stretch_compressed_puncturedCells B₁ I₁ H₁ C
  exact ⟨cover.castRegion hRebuild⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_uniform_outerCapAuxiliaryCover_p2mProof_581488198979 := @ContinuousRectangleTilings.exists_uniform_outerCapAuxiliaryCover_p2mProof_581488198979
