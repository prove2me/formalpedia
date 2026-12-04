-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_uniform_auxiliaryCap_primitiveCover
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:53:40.669884+00:00
-- url     : https://prove2.me/submissions/010c8a67-9af4-4cc2-9fa5-f2d53e3efbd0

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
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
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_c8.hex_38.Def_RectangleTilingsFatComplexAssembly
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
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

/-!
# Positive filling of the actual mixed projected exterior

The finite exterior chart supplies the cells and their face windows.
The checked routed macro-hole theorem builds the crossing packets and
the positive residual tiling in every cell.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

theorem exists_cohortRoutingFrames {V : Type} [LinearOrder V] (B : V → HalfOpenLatticeBox 3)
    (g : ℤ) (hFat : ∀ t j, g ≤ (B t).upper j - (B t).lower j)
    (D W : ℕ) (hWide : (2 * D + W : ℕ) ≤ g) :
    ∃ frame : ∀ t s, t < s → FatRectangularFaceAdjacent g (B t) (B s) →
        OrientedFatFaceFrame B D t s,
      ∀ t s hOrder hAdj j, j ≠ (frame t s hOrder hAdj).frame.axis →
        (W : ℤ) ≤ (frame t s hOrder hAdj).frame.box.upper j - (frame t s hOrder hAdj).frame.box.lower j := by
  have hD : (D : ℤ) ≤ g := by
    have hd : (0 : ℤ) ≤ D := Int.natCast_nonneg _
    have hw : (0 : ℤ) ≤ W := Int.natCast_nonneg _
    push_cast at hWide
    omega
  have h (t s : V) (_hOrder : t < s) (hAdj : FatRectangularFaceAdjacent g (B t) (B s)) :
      ∃ f : OrientedFatFaceFrame B D t s, ∀ j ≠ f.frame.axis,
        (W : ℤ) ≤ f.frame.box.upper j - f.frame.box.lower j := by
    obtain ⟨f, hf⟩ := exists_orientedFatFaceFrame_of_contact B D g hAdj
      (fun j => ⟨hD.trans (hFat t j), hD.trans (hFat s j)⟩)
    refine ⟨f, fun j hj => ?_⟩
    have hg := hf j hj
    push_cast at hWide
    omega
  choose frame wide using h
  exact ⟨frame, wide⟩



end ContinuousRectangleTilings

end

/-! Routed compressed cap geometry and a uniform stretched primitive count. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem disjoint_cells_compressCutBox {S : Fin 3 → Finset ℤ} {M : ℕ+} {keep : ℕ}
    (C : ∀ i, FiniteCutCompression (S i) M keep) {A B : HalfOpenLatticeBox 3}
    (hA : UsesCuts S A) (hB : UsesCuts S B)
    (hAPos : ∀ j, A.lower j < A.upper j) (hBPos : ∀ j, B.lower j < B.upper j)
    (hd : Disjoint A.cells B.cells) :
    Disjoint (compressCutBox C A).cells (compressCutBox C B).cells := by
  have hs := compressCutBox_separated C hA hB (le_refl (0 : ℤ)) (Int.natCast_nonneg keep)
    (HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hAPos hBPos hd)
  apply Set.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp (hs.disjoint_finsetCells le_rfl)
    (((compressCutBox C A).mem_finsetCells_iff u).mpr hu)
    (((compressCutBox C B).mem_finsetCells_iff u).mpr hv)

private theorem finset_puncture_chargeCatalogue {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (M : ℕ+) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι : Type} (old : Finset ι) (H : ι → HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 3)
    {N : ℕ} (hCount : old.card ≤ N)
    (hDis : (old : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells))
    (hSub : ∀ p ∈ old, (H p).finsetCells ⊆ B.finsetCells) :
    finiteRegionCharge Q (B.finsetCells \ old.biUnion (fun p => (H p).finsetCells)) ∈
      puncturedBoxChargeCatalogueThree Q M N := by
  classical
  let e : Fin old.card ≃ ↥old := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have he : (Finset.univ : Finset (Fin old.card)).biUnion (fun j => (H (e j).val).finsetCells) =
      old.biUnion (fun p => (H p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => ⟨(e j).val, (e j).property, h⟩,
      fun ⟨p, hp, hu⟩ => ⟨e.symm ⟨p, hp⟩, by simpa using hu⟩⟩
  rw [← he]
  apply hQ.puncturedBox_charge_mem_catalogue_three M M.pos hM hCount
  · intro j _ k _ h
    exact hDis (e j).property (e k).property (fun he => h (e.injective (Subtype.ext he)))
  · exact fun j => hSub _ (e j).property

private theorem frame_avoids_interior {V : Type} {B : V → HalfOpenLatticeBox 3}
    {D : ℕ} (f : FatFaceFrame B D) (A : HalfOpenLatticeBox 3) (v : V)
    (hv : v = f.lowerCell ∨ v = f.upperCell)
    (hGap : ∀ j, (B v).lower j + (D : ℤ) ≤ A.lower j ∧ A.upper j + (D : ℤ) ≤ (B v).upper j) :
    Disjoint f.box.finsetCells A.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv'
  have h := (f.box.mem_finsetCells_iff u).mp hu f.axis
  have h' := (A.mem_finsetCells_iff u).mp hv' f.axis
  rcases hv with rfl | rfl
  · have hc := hGap f.axis
    have hl := f.lowerFace
    have hB := f.boxLower
    omega
  · have hc := hGap f.axis
    have hu := f.upperFace
    have hB := f.boxUpper
    omega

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

/-- A neutral bounded-count chart with bounded separated interior
holes admits a uniform count of auxiliary upper primitives. Only its
compressed representative is sent to the positive D3 filler.
Stretching afterward exactly restores all original cuts. -/
theorem exists_uniform_auxiliaryCap_primitiveCover_p2mProof_f10b10cbbfeb (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (N oldCount oldBound : ℕ),
      ∃ fat margin bound : ℕ, 0 < fat ∧ 0 < margin ∧
      ∀ {V ι : Type} [Fintype V]
        (B : V → HalfOpenLatticeBox 3) (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3),
        Fintype.card V ≤ N → (∀ v, (old v).card ≤ oldCount) →
        (Pairwise fun v w => Disjoint (B v).cells (B w).cells) →
        (∀ v j, (fat : ℤ) ≤ (B v).upper j - (B v).lower j) →
        (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
          (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
        (∀ v p, p ∈ old v → ∀ j, (B v).lower j + (margin : ℤ) ≤ (H v p).lower j ∧
          (H v p).upper j + (margin : ℤ) ≤ (B v).upper j) →
        (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (margin : ℤ)) →
        ∀ root : V, (∀ v, Relation.ReflTransGen (fun v w => FatRectangularFaceAdjacent fat (B v) (B w)) root v) →
        finiteRegionCharge (auxiliaryBarPalette M c d) (cohortPuncturedCells B old H) = 0 →
        Nonempty (AuxiliaryBasePrimitiveCover M width bound (cohortPuncturedCells B old H)) := by
  classical
  let Q := auxiliaryBarPalette M c d
  have hQ : TwoAxisCondition Q := auxiliaryBarPalette_twoAxisCondition M c d hcd
  obtain ⟨D, _, solve⟩ := hQ.exists_routedFatComplex_physicalHole_fill_three
  let period : ℕ+ := ⟨(M : ℕ) * (c : ℕ) * (d : ℕ) * (D + 1),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos) (by omega)⟩
  have hBase : 0 < (M : ℕ) * (c : ℕ) * (d : ℕ) := Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos
  have hDM : D ≤ (period : ℕ) := by
    have hOne : 1 ≤ (M : ℕ) * (c : ℕ) * (d : ℕ) := hBase
    exact (Nat.le_succ D).trans (by simpa only [one_mul] using Nat.mul_le_mul_right (D + 1) hOne)
  have hDiv : (M : ℕ) ∣ (period : ℕ) :=
    ((dvd_mul_right _ (c : ℕ)).trans (dvd_mul_right _ (d : ℕ))).trans (dvd_mul_right _ _)
  have hSide : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ) :=
    fun R hR j => (auxiliaryBar_commonPeriod M c d hR j).trans (dvd_mul_right _ _)
  obtain ⟨minimum, a, hMin, haA, _, solve⟩ := solve period hSide hDM
  refine ⟨minimum, hMin, ?_⟩
  intro N oldCount oldBound
  let catalogue := puncturedBoxChargeCatalogueThree Q period oldCount
  obtain ⟨K, gap, room, solve⟩ := solve N oldCount oldBound catalogue
  let reach := a * (period : ℕ) + gap
  let span := 2 * gap + K * (a * (period : ℕ) + period + gap)
  let fat := room + 2 * reach + span + 1
  let keep := fat + reach + oldBound + 1
  let bound := (compressedCohortBoundingCube period keep N oldCount).finsetCells.card
  have hA : 0 < a := hMin.trans_le haA
  have hReach : 0 < reach := (Nat.mul_pos hA period.pos).trans_le (Nat.le_add_right _ _)
  have hFat : 0 < fat := by dsimp [fat]; omega
  refine ⟨fat, reach, bound, hFat, hReach, ?_⟩
  intro V ι _ B old H hN hCount hDis hWide hOldSize hInterior hApart root hConn hZero
  have hKeep : 0 < keep := by dsimp [keep]; omega
  have hCut (j : Fin 3) := exists_finiteCutCompression (cohortChartCuts B old H j) period keep hKeep
  let C (j : Fin 3) := Classical.choice (hCut j)
  let B' (v : V) := compressCutBox C (B v)
  let H' (v : V) (p : ι) := compressCutBox C (H v p)
  have hfKeep : (fat : ℤ) ≤ keep := by dsimp [keep]; omega
  have hrKeep : (reach : ℤ) ≤ keep := by dsimp [keep]; omega
  have hOldKeep : (oldBound : ℤ) ≤ keep := by dsimp [keep]; omega
  have hOrd (v : V) (j : Fin 3) : (B v).lower j < (B v).upper j := by
    have h := hWide v j
    omega
  have hB' (v : V) (j : Fin 3) : (fat : ℤ) ≤ (B' v).upper j - (B' v).lower j :=
    compressCutBox_width_ge C (cohortChartCuts_box B old H v) fat (Int.natCast_nonneg _) hfKeep j (hWide v j)
  have hDis' : Pairwise (fun t s : V => Disjoint (B' t).cells (B' s).cells) :=
    fun t s h => disjoint_cells_compressCutBox C (cohortChartCuts_box B old H t) (cohortChartCuts_box B old H s)
      (hOrd t) (hOrd s) (hDis h)
  have hNested (v : V) (p : ι) (hp : p ∈ old v) : (H v p).IsNestedIn (B v) := by
    intro j
    have hs := hOldSize v p hp j
    have hw := hInterior v p hp j
    omega
  have hNested' (v : V) (p : ι) (hp : p ∈ old v) : (H' v p).IsNestedIn (B' v) :=
    compressCutBox_nested C (cohortChartCuts_hole B old H v hp) (cohortChartCuts_box B old H v) (hNested v p hp)
  have hSize' (v : V) (p : ι) (hp : p ∈ old v) (j : Fin 3) :
      (minimum : ℤ) ≤ (H' v p).upper j - (H' v p).lower j ∧
        (H' v p).upper j - (H' v p).lower j ≤ (oldBound : ℤ) := by
    change (minimum : ℤ) ≤ (compressCutBox C (H v p)).upper j - (compressCutBox C (H v p)).lower j ∧ _
    rw [compressCutBox_width_eq_of_le C (cohortChartCuts_hole B old H v hp) j (hNested v p hp j).2.1
      ((hOldSize v p hp j).2.trans hOldKeep)]
    exact hOldSize _ _ hp j
  have hGap' (v : V) (p : ι) (hp : p ∈ old v) (j : Fin 3) :
      (B' v).lower j + (reach : ℤ) ≤ (H' v p).lower j ∧
        (H' v p).upper j + (reach : ℤ) ≤ (B' v).upper j := by
    have hl := ((C j).distances _ (cohortChartCuts_box B old H v j).1
      _ (cohortChartCuts_hole B old H v hp j).1 (hNested v p hp j).1).1
    have hu := ((C j).distances _ (cohortChartCuts_hole B old H v hp j).2
      _ (cohortChartCuts_box B old H v j).2 (hNested v p hp j).2.2).1
    have he := hInterior v p hp j
    dsimp only [B', H', compressCutBox]
    omega
  have hSep' (v : V) : (old v : Set ι).Pairwise fun p q => (H' v p).SeparatedBy (H' v q) (reach : ℤ) :=
    fun _ hp _ hq h => compressCutBox_separated C (cohortChartCuts_hole B old H v hp)
      (cohortChartCuts_hole B old H v hq) (Int.natCast_nonneg _) hrKeep (hApart v hp hq h)
  have hq (v : V) :
      finiteRegionCharge Q ((B' v).finsetCells \ (old v).biUnion (fun p => (H' v p).finsetCells)) =
        finiteRegionCharge Q ((B v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) := by
    exact region_charge_compress_eq B old H C hQ hSide (fun v j => (hOrd v j).le) hNested
      (fun v _ hp _ hq h => (hApart v hp hq h).disjoint_finsetCells (Int.natCast_nonneg _))
      (fun v _ hp _ hq h => (hSep' v hp hq h).disjoint_finsetCells (Int.natCast_nonneg _)) v
  let U := cohortPuncturedCells B' old H'
  have hZero' : finiteRegionCharge Q U = 0 := by
    rw [← hZero]
    unfold U cohortPuncturedCells
    change finiteRegionCharge Q (Finset.univ.biUnion _) = finiteRegionCharge Q (Finset.univ.biUnion _)
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun t _ s _ h =>
        (Finset.disjoint_left.mpr fun u ht hs => Set.disjoint_left.mp (hDis' h)
          (((B' t).mem_finsetCells_iff u).mp ht) (((B' s).mem_finsetCells_iff u).mp hs)).mono
            Finset.sdiff_subset Finset.sdiff_subset),
      Finset.sum_biUnion (fun t _ s _ h =>
        (Finset.disjoint_left.mpr fun u ht hs => Set.disjoint_left.mp (hDis h)
          (((B t).mem_finsetCells_iff u).mp ht) (((B s).mem_finsetCells_iff u).mp hs)).mono
            Finset.sdiff_subset Finset.sdiff_subset)]
    exact Finset.sum_congr rfl (fun t _ => hq t)
  let adj (t s : V) := FatRectangularFaceAdjacent (fat : ℤ) (B t) (B s)
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hFrame : ((2 * reach + span : ℕ) : ℤ) ≤ fat := by dsimp [fat]; omega
  obtain ⟨F, hF⟩ := exists_cohortRoutingFrames B' fat hB' reach span hFrame
  let frame (t s : V) (hts : t < s) (he : adj t s) :=
    F t s hts (compressCutBox_fatFace C (cohortChartCuts_box B old H t) (cohortChartCuts_box B old H s)
      (Int.natCast_nonneg _) hfKeep he)
  have hGap : (gap : ℤ) ≤ reach := by exact_mod_cast (show gap ≤ reach by dsimp [reach]; omega)
  have hMinRoom : (room : ℤ) ≤ fat := by dsimp [fat]; omega
  have hTiling : FiniteRegionTiling Q U := by
    apply solve B' old H' hN hDis' (fun t j => hMinRoom.trans (hB' t j)) hCount hNested' hSize'
      (fun t p hp j => by
        have h := hGap' t p hp j
        exact ⟨Or.inr (by omega), Or.inr (by omega)⟩)
      (fun t p hp q hq h => by
        rcases hSep' t hp hq h with ⟨j, h | h⟩
        · exact ⟨j, Or.inl (by omega)⟩
        · exact ⟨j, Or.inr (by omega)⟩)
      adj root (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) hConn ?_ hZero' frame ?_ ?_
    · intro t
      rw [hq t]
      exact finset_puncture_chargeCatalogue hQ period hSide (old t) (H t) (B t) (hCount t)
        (fun _ hp _ hq h => (hApart t hp hq h).disjoint_finsetCells (Int.natCast_nonneg _))
        (fun p hp => (hNested t p hp).finsetCells_subset)
    · intro t s hLt hAdj j hj
      exact_mod_cast hF t s hLt _ j hj
    · intro t s hLt hAdj
      let f := (frame t s hLt hAdj).frame
      apply Finset.disjoint_left.mpr
      intro u hu hv
      have hx (w : V) (he : w = f.lowerCell ∨ w = f.upperCell)
          (hw : u ∈ (old w).biUnion (fun p => (H' w p).finsetCells)) : False := by
        obtain ⟨p, hp, hw⟩ := Finset.mem_biUnion.mp hw
        exact Finset.disjoint_left.mp (frame_avoids_interior f (H' w p) w he (hGap' w p hp)) hu hw
      rcases (frame t s hLt hAdj).incident with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases Finset.mem_union.mp hv with ht | hs
      · exact hx t (Or.inl h₁.symm) ht
      · exact hx s (Or.inr h₂.symm) hs
      · exact hx t (Or.inr h₂.symm) ht
      · exact hx s (Or.inl h₁.symm) hs
  obtain ⟨tiles, hTiles, hCover⟩ := hTiling
  have hMax : tiles.card ≤ bound :=
    finiteTileCount_le_regionCard tiles hTiles (hCover.symm ▸
      compressed_puncturedCells_subset_cube B old H C hN hCount)
  let φ := fun j => (C j).stretch
  let cover := AuxiliaryBasePrimitiveCover.stretchAuxiliaryTiles M c d width bound period hc hd hDiv φ
    (fun j => (C j).mono) (fun j => (C j).admissible) tiles hMax hTiles
  have he : stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells) = cohortPuncturedCells B old H := by
    rw [hCover]
    exact stretch_compressed_puncturedCells B old H C
  exact ⟨cover.castRegion he⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_uniform_auxiliaryCap_primitiveCover_p2mProof_f10b10cbbfeb := @ContinuousRectangleTilings.exists_uniform_auxiliaryCap_primitiveCover_p2mProof_f10b10cbbfeb
