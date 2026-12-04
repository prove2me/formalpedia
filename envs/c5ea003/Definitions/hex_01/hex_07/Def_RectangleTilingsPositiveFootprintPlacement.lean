-- Prove2me | Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
-- name    : RectangleTilingsPositiveFootprintPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:21.137822+00:00
-- url     : https://prove2.me/theorems/0107ed71-5f9d-54b1-8b39-0976322bea85
-- title:
--   RectangleTilingsPositiveFootprintPlacement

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_e8.hex_c0.Def_RectangleTilingsProjectedFootprintRepresentatives
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_1b.hex_38.Def_RectangleTilingsPositiveInventory
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision

/-! Positive projected footprints at disjoint residue-correct anchors. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem periodPalette_twoAxisCondition (M : ℕ+) : TwoAxisCondition (periodPalette M) := by
  intro i j hij p q hp hq
  have haxes : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hk, hk'⟩ := haxes i j hij
  refine ⟨axisBar k M, periodBar_mem M k, ?_, ?_⟩
  · simpa only [axisBar_other hk.symm] using hp.not_dvd_one
  · simpa only [axisBar_other hk'.symm] using hq.not_dvd_one

theorem periodPalette_side_dvd (M : ℕ+) : ∀ R ∈ periodPalette M, ∀ i, (R i : ℕ) ∣ (M : ℕ) := by
  intro R hR i
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
  by_cases hi : i = j
  · subst i
    simp [axisBar_same]
  · simp [axisBar_other hi]

theorem footprintCharge_anchor_congr (M : ℕ+) (i : Fin 4) (a : Atom P) (p : Site 3)
    (hp : ∀ j, Int.ModEq ((M : ℕ) : ℤ) (p j) (a.anchor j)) :
    footprintCharge M i {a with anchor := p} = footprintCharge M i a := by
  rw [← arrayFootprint_charge M i {a with anchor := p} 1 (Nat.ModEq.refl _),
    ← arrayFootprint_charge M i a 1 (Nat.ModEq.refl _)]
  exact (periodPalette_twoAxisCondition M).finiteRegionCharge_eq_of_box_modEq_three
    (M : ℕ) (periodPalette_side_dvd M) p a.anchor
    (fun j => 1 * (deleteAxisBox i a.tile.val j : ℕ))
    (fun j => 1 * (deleteAxisBox i a.tile.val j : ℕ)) hp (fun _ => Nat.ModEq.refl _)

def footprintPackingWidth (M scale g n : ℕ) : ℕ :=
  2 * g + n * (scale * M + g + M) + M + scale * M

/-- Assign distinct whole-column lanes to a finite positive array
inventory and preserve every requested phase. -/
theorem exists_positiveFootprintPlacement (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n scale g : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (B : HalfOpenLatticeBox 3) (atoms : Fin n → Atom P)
    (hB : ∀ j, (footprintPackingWidth (M : ℕ) scale g n : ℤ) ≤ B.upper j - B.lower j) :
    ∃ placed : Fin n → Atom P,
      (∀ j, (placed j).tile = (atoms j).tile ∧ (placed j).height = (atoms j).height ∧
        ∀ k, Int.ModEq ((M : ℕ) : ℤ) ((placed j).anchor k) ((atoms j).anchor k)) ∧
      (∀ j k, B.lower k + (g : ℤ) ≤ (arrayFootprint i (placed j) scale).lower k ∧
        (arrayFootprint i (placed j) scale).upper k + (g : ℤ) ≤ B.upper k) ∧
      (∀ j k, j ≠ k → (arrayFootprint i (placed j) scale).SeparatedBy
        (arrayFootprint i (placed k) scale) (g : ℤ)) ∧
      FiniteRegionTiling (deleteAxisPalette P i)
        ((Finset.univ : Finset (Fin n)).biUnion fun j => (arrayFootprint i (placed j) scale).finsetCells) ∧
      finiteRegionCharge (periodPalette M)
        ((Finset.univ : Finset (Fin n)).biUnion fun j => (arrayFootprint i (placed j) scale).finsetCells) =
        ∑ j : Fin n, footprintCharge M i (atoms j) := by
  classical
  let width : ℤ := (scale * (M : ℕ) : ℕ)
  let stride : ℤ := width + (g : ℤ) + ((M : ℕ) : ℤ)
  let start (j : Fin n) (k : Fin 3) := B.lower k + (g : ℤ) +
    (if k = 0 then (j.val : ℤ) * stride else 0)
  have hs0 : 0 ≤ stride := by dsimp [stride, width]; positivity
  have hae (j : Fin n) (k : Fin 3) : ∃ x : ℤ,
      start j k ≤ x ∧ x < start j k + ((M : ℕ) : ℤ) ∧
      Int.ModEq ((M : ℕ) : ℤ) x ((atoms j).anchor k) := by
    obtain ⟨x, hl, hu, hm, _⟩ := exists_residueCorrect_avoiding_endpoints ∅ 0 (M : ℕ) 0
      (start j k) ((atoms j).anchor k) (by simp) M.pos
    exact ⟨x, hl, by simpa [endpointAvoidanceWidth] using hu, hm⟩
  choose pos hposLower hposUpper hres using hae
  let placed (j : Fin n) : Atom P := { atoms j with anchor := pos j }
  have hwidth (j : Fin n) (k : Fin 3) :
      (arrayFootprint i (placed j) scale).upper k ≤ pos j k + width := by
    have ht := Nat.le_of_dvd M.pos (hM (atoms j).tile.val (atoms j).tile.property (i.succAbove k))
    have hw := Nat.mul_le_mul_left scale ht
    change pos j k + ((scale * (deleteAxisBox i (atoms j).tile.val k : ℕ) : ℕ) : ℤ) ≤ pos j k + width
    have h := Int.ofNat_le.mpr hw
    change ((scale * (deleteAxisBox i (atoms j).tile.val k : ℕ) : ℕ) : ℤ) ≤ width at h
    omega
  have hFit (j : Fin n) (k : Fin 3) :
      B.lower k + (g : ℤ) ≤ (arrayFootprint i (placed j) scale).lower k ∧
        (arrayFootprint i (placed j) scale).upper k + (g : ℤ) ≤ B.upper k := by
    have hlow := hposLower j k
    have hhi := hposUpper j k
    have hw := hwidth j k
    have hj : (j.val : ℤ) ≤ (n : ℤ) := by exact_mod_cast j.isLt.le
    have hmul := mul_le_mul_of_nonneg_right hj hs0
    have hmul0 : 0 ≤ (n : ℤ) * stride := mul_nonneg (Int.natCast_nonneg _) hs0
    have hB' : 2 * (g : ℤ) + (n : ℤ) * stride + ((M : ℕ) : ℤ) + width ≤ B.upper k - B.lower k := by
      simpa only [footprintPackingWidth, stride, width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hB k
    change B.lower k + (g : ℤ) ≤ pos j k ∧
      (arrayFootprint i (placed j) scale).upper k + (g : ℤ) ≤ B.upper k
    by_cases hk : k = 0
    · simp only [start, if_pos hk] at hlow hhi
      have hj0 := mul_nonneg (Int.natCast_nonneg j.val) hs0
      omega
    · simp only [start, if_neg hk, add_zero] at hlow hhi
      omega
  have horder (j k : Fin n) (hjk : j.val < k.val) :
      (arrayFootprint i (placed j) scale).upper 0 + (g : ℤ) ≤
        (arrayFootprint i (placed k) scale).lower 0 := by
    have hj : (j.val : ℤ) + 1 ≤ (k.val : ℤ) := by omega
    have hl := mul_le_mul_of_nonneg_right hj hs0
    rw [add_mul, one_mul] at hl
    have hbefore := hposUpper j 0
    have hafter := hposLower k 0
    have hw := hwidth j 0
    simp [start] at hbefore hafter
    change (arrayFootprint i (placed j) scale).upper 0 + (g : ℤ) ≤ pos k 0
    have hStride : stride = width + (g : ℤ) + ((M : ℕ) : ℤ) := rfl
    omega
  have hSep (j k : Fin n) (hne : j ≠ k) :
      (arrayFootprint i (placed j) scale).SeparatedBy (arrayFootprint i (placed k) scale) (g : ℤ) := by
    rcases lt_or_gt_of_ne (fun he : j.val = k.val => hne (Fin.ext he)) with hj | hk
    · exact ⟨0, Or.inl (horder j k hj)⟩
    · exact ⟨0, Or.inr (horder k j hk)⟩
  have hdis : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun j => (arrayFootprint i (placed j) scale).finsetCells) := by
    intro j _ k _ hne
    exact (hSep j k hne).disjoint_finsetCells (Int.natCast_nonneg _)
  refine ⟨placed, fun j => ⟨rfl, rfl, hres j⟩, hFit, hSep, ?_, ?_⟩
  · exact FiniteRegionTiling.biUnion _ _ hdis (fun j _ => arrayFootprint_positive i (placed j) scale)
  · unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdis]
    apply Finset.sum_congr rfl
    intro j _
    change finiteRegionCharge (periodPalette M) (arrayFootprint i (placed j) scale).finsetCells = _
    rw [arrayFootprint_charge M i (placed j) scale ha]
    exact footprintCharge_anchor_congr M i (atoms j) (pos j) (hres j)

theorem footprintPackingWidth_mono (M scale g : ℕ) {n N : ℕ} (h : n ≤ N) :
    footprintPackingWidth M scale g n ≤ footprintPackingWidth M scale g N := by
  unfold footprintPackingWidth
  have hm := Nat.mul_le_mul_right (scale * M + g + M) h
  omega

private theorem sum_get_footprints (M : ℕ+) (i : Fin 4) (l : List (Atom P)) :
    (∑ j : Fin l.length, footprintCharge M i (l.get j)) =
      footprintInventoryCharge M i (l : Multiset (Atom P)) := by
  have h := congrArg (fun l : List (Atom P) => footprintInventoryCharge M i (l : Multiset (Atom P)))
    (List.ofFn_get l)
  change footprintInventoryCharge M i ((List.ofFn l.get : List (Atom P)) : Multiset (Atom P)) =
    footprintInventoryCharge M i (l : Multiset (Atom P)) at h
  rw [← h]
  simp [footprintInventoryCharge, multisetInventoryCharge]

/-- A finite charge alphabet has one uniform positive placement budget.
The target box, clearance, scale and common literal type are chosen afterward. -/
theorem exists_uniform_footprintCatalogue_placement (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (catalogue : Finset (Base M)) :
    ∃ K : ℕ, ∀ q ∈ catalogue, q ∈ footprintIdeal P M i →
      ∀ (scale g h : ℕ) (B : HalfOpenLatticeBox 3), Nat.ModEq (M : ℕ) scale 1 →
      (∀ j, (footprintPackingWidth (M : ℕ) scale g K : ℤ) ≤ B.upper j - B.lower j) →
      ∃ n ≤ K, ∃ placed : Fin n → Atom P,
        (∀ j, (placed j).height = h) ∧
        (∀ j k, B.lower k + (g : ℤ) ≤ (arrayFootprint i (placed j) scale).lower k ∧
          (arrayFootprint i (placed j) scale).upper k + (g : ℤ) ≤ B.upper k) ∧
        (∀ j k, j ≠ k → (arrayFootprint i (placed j) scale).SeparatedBy
          (arrayFootprint i (placed k) scale) (g : ℤ)) ∧
        FiniteRegionTiling (deleteAxisPalette P i)
          ((Finset.univ : Finset (Fin n)).biUnion fun j => (arrayFootprint i (placed j) scale).finsetCells) ∧
        finiteRegionCharge (periodPalette M)
          ((Finset.univ : Finset (Fin n)).biUnion fun j => (arrayFootprint i (placed j) scale).finsetCells) = q := by
  classical
  let eligible := catalogue.filter (fun q => q ∈ footprintIdeal P M i)
  have hr (q : ↥eligible) : ∃ s : Multiset (Atom P), footprintInventoryCharge M i s = q.val := by
    have ho : q.val ∈ (footprintIdeal P M i).toAddSubgroup := (Finset.mem_filter.mp q.property).2
    rw [footprintIdeal_eq_footprintInventoryGroup M i hM] at ho
    exact ho
  choose rep hRep using hr
  let K := eligible.attach.sup (fun q => (rep q).card)
  refine ⟨K, fun q hq hq' scale g h B hphase hB => ?_⟩
  let v : ↥eligible := ⟨q, Finset.mem_filter.mpr ⟨hq, hq'⟩⟩
  obtain ⟨l, hl⟩ := Quotient.exists_rep (rep v)
  change (l : Multiset (Atom P)) = rep v at hl
  have hn : l.length ≤ K := by
    change (l : Multiset (Atom P)).card ≤ K
    rw [hl]
    exact Finset.le_sup (f := fun q : ↥eligible => (rep q).card) (Finset.mem_attach eligible v)
  let atoms (j : Fin l.length) := { l.get j with height := h }
  have hWidth (j : Fin 3) : (footprintPackingWidth (M : ℕ) scale g l.length : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (footprintPackingWidth_mono _ _ _ hn)).trans (hB j)
  obtain ⟨placed, htypes, hgap, hsep, ht, hcharge⟩ :=
    exists_positiveFootprintPlacement M i hM l.length scale g hphase B atoms hWidth
  have hs : (∑ j : Fin l.length, footprintCharge M i (atoms j)) = q := by
    change (∑ j : Fin l.length, footprintCharge M i (l.get j)) = q
    rw [sum_get_footprints, hl]
    exact hRep v
  exact ⟨l.length, hn, placed, fun j => (htypes j).2.1, hgap, hsep, ht, hcharge.trans hs⟩

end ContinuousRectangleTilings.ProjectedArray


