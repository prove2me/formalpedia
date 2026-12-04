-- Prove2me | Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
-- name    : RectangleTilingsDiagonalFootprintPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:38:55.461183+00:00
-- url     : https://prove2.me/theorems/72157d7e-ee9b-5608-b4df-2ade446b4543
-- title:
--   RectangleTilingsDiagonalFootprintPlacement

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
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance

/-! Place cap arrays so their enlarged enclosures have disjoint projections on every axis. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- Assign disjoint projections on every axis to finite phase-correct array footprints. -/
theorem exists_positiveDiagonalFootprintPlacement (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n scale g : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (B : HalfOpenLatticeBox 3) (atoms : Fin n → Atom P)
    (hB : ∀ j, (footprintPackingWidth (M : ℕ) scale g n : ℤ) ≤ B.upper j - B.lower j) :
    ∃ placed : Fin n → Atom P,
      (∀ j, (placed j).tile = (atoms j).tile ∧ (placed j).height = (atoms j).height ∧
        ∀ k, Int.ModEq ((M : ℕ) : ℤ) ((placed j).anchor k) ((atoms j).anchor k)) ∧
      (∀ j k, B.lower k + (g : ℤ) ≤ (arrayFootprint i (placed j) scale).lower k ∧
        (arrayFootprint i (placed j) scale).upper k + (g : ℤ) ≤ B.upper k) ∧
      (∀ (j k : Fin n), j.val < k.val → ∀ axis,
        (arrayFootprint i (placed j) scale).upper axis + (g : ℤ) ≤
          (arrayFootprint i (placed k) scale).lower axis) ∧
      FiniteRegionTiling (deleteAxisPalette P i)
        ((Finset.univ : Finset (Fin n)).biUnion fun j => (arrayFootprint i (placed j) scale).finsetCells) ∧
      finiteRegionCharge (periodPalette M)
        ((Finset.univ : Finset (Fin n)).biUnion fun j => (arrayFootprint i (placed j) scale).finsetCells) =
        ∑ j : Fin n, footprintCharge M i (atoms j) := by
  classical
  let width : ℤ := (scale * (M : ℕ) : ℕ)
  let stride : ℤ := width + (g : ℤ) + ((M : ℕ) : ℤ)
  let start (j : Fin n) (k : Fin 3) := B.lower k + (g : ℤ) +
    (j.val : ℤ) * stride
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
    dsimp only [start] at hlow hhi
    have hj0 := mul_nonneg (Int.natCast_nonneg j.val) hs0
    omega
  have horder (j k : Fin n) (hjk : j.val < k.val) (axis : Fin 3) :
      (arrayFootprint i (placed j) scale).upper axis + (g : ℤ) ≤
        (arrayFootprint i (placed k) scale).lower axis := by
    have hj : (j.val : ℤ) + 1 ≤ (k.val : ℤ) := by omega
    have hl := mul_le_mul_of_nonneg_right hj hs0
    rw [add_mul, one_mul] at hl
    have hbefore := hposUpper j axis
    have hafter := hposLower k axis
    have hw := hwidth j axis
    dsimp only [start] at hbefore hafter
    change (arrayFootprint i (placed j) scale).upper axis + (g : ℤ) ≤ pos k axis
    have hStride : stride = width + (g : ℤ) + ((M : ℕ) : ℤ) := rfl
    omega
  have hSep (j k : Fin n) (hne : j ≠ k) :
      (arrayFootprint i (placed j) scale).SeparatedBy (arrayFootprint i (placed k) scale) (g : ℤ) := by
    rcases lt_or_gt_of_ne (fun he : j.val = k.val => hne (Fin.ext he)) with hj | hk
    · exact ⟨0, Or.inl (horder j k hj 0)⟩
    · exact ⟨0, Or.inr (horder k j hk 0)⟩
  have hdis : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun j => (arrayFootprint i (placed j) scale).finsetCells) := by
    intro j _ k _ hne
    exact (hSep j k hne).disjoint_finsetCells (Int.natCast_nonneg _)
  refine ⟨placed, fun j => ⟨rfl, rfl, hres j⟩, hFit, horder, ?_, ?_⟩
  · exact FiniteRegionTiling.biUnion _ _ hdis (fun j _ => arrayFootprint_positive i (placed j) scale)
  · unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdis]
    apply Finset.sum_congr rfl
    intro j _
    change finiteRegionCharge (periodPalette M) (arrayFootprint i (placed j) scale).finsetCells = _
    rw [arrayFootprint_charge M i (placed j) scale ha]
    exact footprintCharge_anchor_congr M i (atoms j) (pos j) (hres j)

theorem exists_uniform_outerCapArrays_diagonal_in_room (M : ℕ+) (movie : Fin 4)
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
        (∀ j, (a j).height = height) ∧
        (∀ j t, O.lower t + (gap : ℤ) ≤ (arrayFootprint movie (a j) scale).lower t ∧
          (arrayFootprint movie (a j) scale).upper t + (gap : ℤ) ≤ O.upper t) ∧
        (∀ p q : Fin k, p.val < q.val → ∀ j, (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤
          (arrayFootprint movie (a q) scale).lower j) ∧
        finiteRegionCharge (periodPalette M) (Finset.univ.biUnion fun j => (arrayFootprint movie (a j) scale).finsetCells) =
          finiteRegionCharge (periodPalette M) V := by
  obtain ⟨K, select⟩ := exists_uniform_outerCapArrays_in_room M movie hM N
  refine ⟨K, ?_⟩
  intro ι B I H hCount hNested hApart V hZero scale gap height O hPhase hWide hO
  obtain ⟨k, hk, a, hHeight, _, haApart, _, _, _, haCharge, _⟩ :=
    select B I H hCount hNested hApart hZero scale gap height O hPhase hWide hO
  have hSpace (j : Fin 3) := (Int.ofNat_le.mpr (footprintPackingWidth_mono (M : ℕ) scale gap hk)).trans (hWide j)
  obtain ⟨b, hTypes, hInset, hOrder, _, hbCharge⟩ :=
    exists_positiveDiagonalFootprintPlacement M movie hM k scale gap hPhase O a hSpace
  have hOld : finiteRegionCharge (periodPalette M) (Finset.univ.biUnion (fun j => (arrayFootprint movie (a j) scale).finsetCells)) =
      ∑ j : Fin k, footprintCharge M movie (a j) := by
    classical
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun p _ q _ hpq => (haApart hpq).disjoint_finsetCells (Int.natCast_nonneg gap))]
    exact Finset.sum_congr rfl (fun j _ => arrayFootprint_charge M movie (a j) scale hPhase)
  exact ⟨k, hk, b, fun j => (hTypes j).2.1.trans (hHeight j), hInset, hOrder,
    hbCharge.trans (hOld.symm.trans haCharge)⟩

end ContinuousRectangleTilings.ProjectedArray


