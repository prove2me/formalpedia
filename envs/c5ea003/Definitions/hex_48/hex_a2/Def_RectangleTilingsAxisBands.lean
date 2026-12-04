-- Prove2me | Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
-- name    : RectangleTilingsAxisBands
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:24:51.579501+00:00
-- url     : https://prove2.me/theorems/48a2a76d-d56f-58b2-9e9b-a5a2d4a7a848
-- title:
--   RectangleTilingsAxisBands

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
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Positive tilings by normal bands

A rectangle can have arbitrary sufficiently large width in one direction
provided its transverse widths are common multiples of the palette sides.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- An exact finite partition by translated palette tiles. -/
def FiniteRegionTiling {d : ℕ} (P : Finset (Box d)) (U : Finset (Site d)) : Prop :=
  ∃ T : Finset (AnchoredBox P), (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
    T.biUnion AnchoredBox.finsetCells = U

namespace FiniteRegionTiling

theorem empty {d : ℕ} (P : Finset (Box d)) : FiniteRegionTiling P ∅ := by
  refine ⟨∅, ?_, by simp⟩
  simp

theorem union {d : ℕ} {P : Finset (Box d)} {U V : Finset (Site d)}
    (hU : FiniteRegionTiling P U) (hV : FiniteRegionTiling P V) (hd : Disjoint U V) :
    FiniteRegionTiling P (U ∪ V) := by
  classical
  obtain ⟨T, hT, rfl⟩ := hU
  obtain ⟨S, hS, rfl⟩ := hV
  refine ⟨T ∪ S, ?_, ?_⟩
  · intro B hB C hC hne
    have hB' : B ∈ T ∪ S := hB
    have hC' : C ∈ T ∪ S := hC
    obtain hBT | hBS := Finset.mem_union.mp hB'
    · obtain hCT | hCS := Finset.mem_union.mp hC'
      · exact hT hBT hCT hne
      · exact Finset.disjoint_left.mpr fun u huB huC => Finset.disjoint_left.mp hd
          (Finset.mem_biUnion.mpr ⟨B, hBT, huB⟩) (Finset.mem_biUnion.mpr ⟨C, hCS, huC⟩)
    · obtain hCT | hCS := Finset.mem_union.mp hC'
      · exact Finset.disjoint_left.mpr fun u huB huC => Finset.disjoint_left.mp hd
          (Finset.mem_biUnion.mpr ⟨C, hCT, huC⟩) (Finset.mem_biUnion.mpr ⟨B, hBS, huB⟩)
      · exact hS hBS hCS hne
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_union]
    aesop

theorem charge_eq_zero {d : ℕ} {P : Finset (Box d)} {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) : finiteRegionCharge P U = 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  exact finiteRegionCharge_tile_union T hT

end FiniteRegionTiling

/-- Replace one coordinate interval of a box while keeping its transverse
intervals. -/
def HalfOpenLatticeBox.axisSlab {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (a b : ℤ) : HalfOpenLatticeBox d :=
  ⟨Function.update B.lower i a, Function.update B.upper i b⟩

namespace HalfOpenLatticeBox

theorem mem_axisSlab_finsetCells {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (a b : ℤ) (u : Site d) :
    u ∈ (B.axisSlab i a b).finsetCells ↔
      a ≤ u i ∧ u i < b ∧ ∀ j ≠ i, B.lower j ≤ u j ∧ u j < B.upper j := by
  rw [mem_finsetCells_iff]
  constructor
  · intro h
    have hi := h i
    change Function.update B.lower i a i ≤ u i ∧ u i < Function.update B.upper i b i at hi
    simp only [Function.update_self] at hi
    refine ⟨hi.1, hi.2, fun j hj => ?_⟩
    have h' := h j
    simpa [axisSlab, Function.update_of_ne hj] using h'
  · rintro ⟨h₁, h₂, h₃⟩ j
    by_cases hj : j = i
    · subst j
      simpa [axisSlab] using And.intro h₁ h₂
    · simpa [axisSlab, Function.update_of_ne hj] using h₃ j hj

private theorem axisSlab_finsetCells_empty {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (a : ℤ) :
    (B.axisSlab i a a).finsetCells = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u h
  obtain ⟨hl, hr, _⟩ := (mem_axisSlab_finsetCells B i a a u).mp h
  exact (not_lt_of_ge hl) hr

theorem axisSlab_finsetCells_disjoint {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (a b c : ℤ) :
    Disjoint (B.axisSlab i a b).finsetCells (B.axisSlab i b c).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (not_lt_of_ge ((mem_axisSlab_finsetCells B i b c u).mp hv).1)
    ((mem_axisSlab_finsetCells B i a b u).mp hu).2.1

theorem axisSlab_finsetCells_split {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (B.axisSlab i a b).finsetCells ∪ (B.axisSlab i b c).finsetCells =
      (B.axisSlab i a c).finsetCells := by
  ext u
  simp only [Finset.mem_union, mem_axisSlab_finsetCells]
  constructor
  · rintro (⟨hl, hr, h⟩ | ⟨hl, hr, h⟩)
    · exact ⟨hl, hr.trans_le hbc, h⟩
    · exact ⟨hab.trans hl, hr, h⟩
  · rintro ⟨hl, hr, h⟩
    by_cases hb : u i < b
    · exact Or.inl ⟨hl, hb, h⟩
    · exact Or.inr ⟨le_of_not_gt hb, hr, h⟩

theorem axisSlab_width_tiling {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (i : Fin d) (a : ℤ) (R : ↥P) (n : ℕ)
    (hordered : ∀ j ≠ i, B.lower j ≤ B.upper j)
    (hdvd : ∀ j ≠ i, (R.val j : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (B.axisSlab i a (a + (n : ℤ) * (R.val i : ℤ))).finsetCells := by
  let S := B.axisSlab i a (a + (n : ℤ) * (R.val i : ℤ))
  have hordered' (j : Fin d) : S.lower j ≤ S.upper j := by
    by_cases hj : j = i
    · subst j
      have hn : 0 ≤ (n : ℤ) * (R.val i : ℤ) :=
        mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      simp [S, axisSlab, hn]
    · simpa [S, axisSlab, Function.update_of_ne hj] using hordered j hj
  have hdvd' (j : Fin d) : (R.val j : ℤ) ∣ S.upper j - S.lower j := by
    by_cases hj : j = i
    · subst j
      simp [S, axisSlab, dvd_mul_left]
    · simpa [S, axisSlab, Function.update_of_ne hj] using hdvd j hj
  obtain ⟨T, _, hT, hcov⟩ := exists_multipleGridTiling S R hordered' hdvd'
  exact ⟨T, hT, hcov⟩

/-- Concatenate finitely many normal slabs of prescribed widths. -/
theorem axisSlab_tiling_of_sum {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (B : HalfOpenLatticeBox d) (i : Fin d) (a : ℤ) (s : Finset ι) (width : ι → ℕ)
    (hfill : ∀ R ∈ s, ∀ b : ℤ,
      FiniteRegionTiling P (B.axisSlab i b (b + (width R : ℤ))).finsetCells) :
    FiniteRegionTiling P
      (B.axisSlab i a (a + (∑ R ∈ s, width R : ℕ))).finsetCells := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simpa only [Finset.sum_empty, Nat.cast_zero, add_zero, axisSlab_finsetCells_empty] using
      FiniteRegionTiling.empty P
  | @insert R s hRs ih =>
    let b := a + (width R : ℤ)
    let n := ∑ T ∈ s, width T
    have hleft : FiniteRegionTiling P (B.axisSlab i a b).finsetCells :=
      hfill R (Finset.mem_insert_self _ _) a
    have hright : FiniteRegionTiling P (B.axisSlab i b (b + (n : ℤ))).finsetCells :=
      ih b fun T hT => hfill T (Finset.mem_insert_of_mem hT)
    have h := hleft.union hright (axisSlab_finsetCells_disjoint B i a b (b + (n : ℤ)))
    have hab : a ≤ b := le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hbc : b ≤ b + (n : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [axisSlab_finsetCells_split B i a b _ hab hbc] at h
    simpa only [Finset.sum_insert hRs, Nat.cast_add, ← add_assoc, n, b] using h

/-- A positive sum of widths of a subpalette can be filled with consecutive
bands when the transverse sides are divisible by each subpalette side. -/
theorem axisSlab_tiling_of_sum_widths {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (i : Fin d) (a : ℤ) (Q : Finset (Box d))
    (hQP : Q ⊆ P) (c : Box d → ℕ)
    (hordered : ∀ j ≠ i, B.lower j ≤ B.upper j)
    (hdvd : ∀ R ∈ Q, ∀ j ≠ i, (R j : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P
      (B.axisSlab i a (a + (∑ R ∈ Q, c R * (R i : ℕ) : ℕ))).finsetCells := by
  apply B.axisSlab_tiling_of_sum i a Q (fun R => c R * (R i : ℕ))
  intro R hR b
  rw [Nat.cast_mul]
  exact axisSlab_width_tiling B i b ⟨R, hQP hR⟩ (c R) hordered (hdvd R hR)

@[simp] theorem axisSlab_eq_self {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) :
    B.axisSlab i (B.lower i) (B.upper i) = B := by
  apply HalfOpenLatticeBox.ext
  · exact Function.update_eq_self i B.lower
  · exact Function.update_eq_self i B.upper

end HalfOpenLatticeBox



end ContinuousRectangleTilings


