-- Prove2me | Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
-- name    : RectangleTilingsParticleParking
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:57.865869+00:00
-- url     : https://prove2.me/theorems/6ba894a3-492c-58fe-a7ad-19237f911884
-- title:
--   RectangleTilingsParticleParking

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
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
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-!
# Uniform simultaneous parking of bounded planar boxes

Use Q+P separated candidate squares. A bounded forbidden rectangle can
exclude at most one square, so at least P remain. Round each chosen
anchor to its independently prescribed residue inside that square.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleParking

open SparseDetours

def slotStride (T M g : ℕ) : ℕ := 2 * T + 2 * g + 2 * M + 1
def slotWidth (T M : ℕ) : ℕ := T + M
def threshold (Q P T M g : ℕ) : ℕ := 2 * g + (Q + P) * slotStride T M g + slotWidth T M

def slot (base : HalfOpenLatticeBox 2) (T M g : ℕ) (k : ℕ) : HalfOpenLatticeBox 2 :=
  square (slotWidth T M)
    (point (base.lower 0 + (g : ℤ) + (k : ℤ) * (slotStride T M g : ℤ)) (base.lower 1 + (g : ℤ)))

def BoxMargin (g : ℕ) (base B : HalfOpenLatticeBox 2) : Prop :=
  ∀ i, base.lower i + (g : ℤ) ≤ B.lower i ∧ B.upper i + (g : ℤ) ≤ base.upper i

private theorem slot_lower_sep (base : HalfOpenLatticeBox 2) (T M g i j : ℕ) (hij : i < j) :
    (slot base T M g i).lower 0 + (slotStride T M g : ℤ) ≤ (slot base T M g j).lower 0 := by
  have hD0 : (0 : ℤ) ≤ slotStride T M g := Int.natCast_nonneg _
  have hm := mul_le_mul_of_nonneg_right (show (i : ℤ) + 1 ≤ (j : ℤ) by omega) hD0
  rw [add_mul, one_mul] at hm
  change base.lower 0 + (g : ℤ) + (i : ℤ) * slotStride T M g + slotStride T M g ≤
    base.lower 0 + g + (j : ℤ) * slotStride T M g
  omega

theorem slots_separated (base : HalfOpenLatticeBox 2) (T M g i j : ℕ) (hij : i ≠ j) :
    (slot base T M g i).SeparatedBy (slot base T M g j) (g : ℤ) := by
  have hd : (slotWidth T M : ℤ) + g ≤ slotStride T M g := by
    simp only [slotWidth, slotStride, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hs := slot_lower_sep base T M g i j hlt
    exact ⟨0, Or.inl (by
      change (slot base T M g i).lower 0 + (slotWidth T M : ℤ) + g ≤ (slot base T M g j).lower 0
      omega)⟩
  · have hs := slot_lower_sep base T M g j i hgt
    exact ⟨0, Or.inr (by
      change (slot base T M g j).lower 0 + (slotWidth T M : ℤ) + g ≤ (slot base T M g i).lower 0
      omega)⟩

/-- One bounded forbidden rectangle cannot interfere with two candidate
slots. No disjointness assumption on forbidden rectangles is used. -/
theorem one_forbidden_excludes_at_most_one (base : HalfOpenLatticeBox 2) (T M g : ℕ)
    (O : HalfOpenLatticeBox 2) (hwidth : O.upper 0 - O.lower 0 ≤ (T : ℤ))
    (i j : ℕ) (hi : ¬(slot base T M g i).SeparatedBy O (g : ℤ))
    (hj : ¬(slot base T M g j).SeparatedBy O (g : ℤ)) : i = j := by
  have hbi : ¬((slot base T M g i).upper 0 + (g : ℤ) ≤ O.lower 0 ∨
      O.upper 0 + g ≤ (slot base T M g i).lower 0) := fun h => hi ⟨0, h⟩
  have hbj : ¬((slot base T M g j).upper 0 + (g : ℤ) ≤ O.lower 0 ∨
      O.upper 0 + g ≤ (slot base T M g j).lower 0) := fun h => hj ⟨0, h⟩
  push Not at hbi hbj
  have hd : (slotWidth T M : ℤ) + T + 2 * g < slotStride T M g := by
    simp only [slotWidth, slotStride, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  have hei : (slot base T M g i).upper 0 = (slot base T M g i).lower 0 + (slotWidth T M : ℤ) := rfl
  have hej : (slot base T M g j).upper 0 = (slot base T M g j).lower 0 + (slotWidth T M : ℤ) := rfl
  rcases lt_trichotomy i j with hlt | he | hgt
  · have hs := slot_lower_sep base T M g i j hlt
    omega
  · exact he
  · have hs := slot_lower_sep base T M g j i hgt
    omega

def goodSlots {ι : Type*} (base : HalfOpenLatticeBox 2) (forbidden : Finset ι)
    (O : ι → HalfOpenLatticeBox 2) (Q P T M g : ℕ) : Finset (Fin (Q + P)) := by
  classical
  exact Finset.univ.filter fun k => ∀ t ∈ forbidden,
    (slot base T M g k.val).SeparatedBy (O t) (g : ℤ)

theorem goodSlots_card_ge {ι : Type*} (base : HalfOpenLatticeBox 2) (forbidden : Finset ι)
    (O : ι → HalfOpenLatticeBox 2) (Q P T M g : ℕ) (hcard : forbidden.card ≤ Q)
    (hwidth : ∀ t ∈ forbidden, (O t).upper 0 - (O t).lower 0 ≤ (T : ℤ)) :
    P ≤ (goodSlots base forbidden O Q P T M g).card := by
  classical
  let clear (k : Fin (Q + P)) := ∀ t ∈ forbidden,
    (slot base T M g k.val).SeparatedBy (O t) (g : ℤ)
  let bad := (Finset.univ : Finset (Fin (Q + P))).filter (fun k => ¬clear k)
  have hex (k : ↥bad) : ∃ t ∈ forbidden,
      ¬(slot base T M g k.val.val).SeparatedBy (O t) (g : ℤ) := by
    have hh := (Finset.mem_filter.mp k.property).2
    simpa only [clear, not_forall, exists_prop] using hh
  choose excluded hmem hbad using hex
  have hinj : Function.Injective excluded := by
    intro i j he
    apply Subtype.ext
    apply Fin.ext
    have hj := hbad j
    rw [← he] at hj
    exact one_forbidden_excludes_at_most_one base T M g (O (excluded i))
      (hwidth _ (hmem i)) _ _ (hbad i) hj
  have hc := Finset.card_le_card_of_injOn excluded
    (s := (Finset.univ : Finset ↥bad)) (t := forbidden) (fun k _ => hmem k) hinj.injOn
  simp only [Finset.card_univ, Fintype.card_coe] at hc
  have hp := (Finset.univ : Finset (Fin (Q + P))).card_filter_add_card_filter_not clear
  change (goodSlots base forbidden O Q P T M g).card + bad.card = _ at hp
  simp only [Finset.card_univ, Fintype.card_fin] at hp
  omega

theorem slot_margin (base : HalfOpenLatticeBox 2) (Q P T M g : ℕ)
    (hbase : ∀ i, (threshold Q P T M g : ℤ) ≤ base.upper i - base.lower i)
    (k : Fin (Q + P)) : BoxMargin g base (slot base T M g k.val) := by
  have hk : (k.val : ℤ) * (slotStride T M g : ℤ) ≤ ((Q + P : ℕ) : ℤ) * slotStride T M g :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (Int.natCast_nonneg _)
  have hk0 : (0 : ℤ) ≤ (k.val : ℤ) * (slotStride T M g : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hn0 : (0 : ℤ) ≤ ((Q + P : ℕ) : ℤ) * (slotStride T M g : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp only [Nat.cast_add] at hk hn0
  have hb0 := hbase 0
  have hb1 := hbase 1
  simp only [threshold, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb0 hb1
  intro i
  fin_cases i
  · change base.lower 0 + (g : ℤ) ≤ base.lower 0 + g + (k.val : ℤ) * slotStride T M g ∧
      base.lower 0 + g + (k.val : ℤ) * slotStride T M g + slotWidth T M + g ≤ base.upper 0
    constructor <;> omega
  · change base.lower 1 + (g : ℤ) ≤ base.lower 1 + g ∧
      base.lower 1 + g + slotWidth T M + g ≤ base.upper 1
    constructor <;> omega

private theorem separatedBy_nested_left {A B O : HalfOpenLatticeBox 2} {g : ℤ}
    (hAB : A.IsNestedIn B) (hBO : B.SeparatedBy O g) : A.SeparatedBy O g := by
  obtain ⟨i, hi | hi⟩ := hBO
  · exact ⟨i, Or.inl (by have := (hAB i).2.2; omega)⟩
  · exact ⟨i, Or.inr (by have := (hAB i).1; omega)⟩

private theorem separatedBy_nested_right {A B O : HalfOpenLatticeBox 2} {g : ℤ}
    (hAB : A.SeparatedBy B g) (hOB : O.IsNestedIn B) : A.SeparatedBy O g := by
  obtain ⟨i, hi | hi⟩ := hAB
  · exact ⟨i, Or.inl (by have := (hOB i).1; omega)⟩
  · exact ⟨i, Or.inr (by have := (hOB i).2.2; omega)⟩

/-- Put a requested natural-sided box into any one slot with an arbitrary
independently prescribed residue on each coordinate. -/
theorem exists_residue_box_in_slot (base : HalfOpenLatticeBox 2) (T M g k : ℕ) (hM : 0 < M)
    (size : Fin 2 → ℕ) (hsize : ∀ i, size i ≤ T) (residue : Site 2) :
    ∃ anchor : Site 2, (∀ i, Int.ModEq (M : ℤ) (anchor i) (residue i)) ∧
      (runGeometryBox anchor size).IsNestedIn (slot base T M g k) := by
  let anchor (i : Fin 2) := residue i + roundUpMultiple M ((slot base T M g k).lower i - residue i)
  have ha (i : Fin 2) := roundUpMultiple_spec hM ((slot base T M g k).lower i - residue i)
  refine ⟨anchor, ?_, ?_⟩
  · intro i
    have hh := (Int.ModEq.refl (residue i)).add (Int.modEq_zero_iff_dvd.mpr (ha i).1)
    simpa only [anchor, add_zero] using hh
  · intro i
    have hh := ha i
    have hs : (size i : ℤ) ≤ T := by exact_mod_cast hsize i
    have hs0 := Int.natCast_nonneg (size i)
    change (slot base T M g k).lower i ≤ anchor i ∧ anchor i ≤ anchor i + (size i : ℤ) ∧
      anchor i + (size i : ℤ) ≤ (slot base T M g k).upper i
    have he : (slot base T M g k).upper i = (slot base T M g k).lower i + (slotWidth T M : ℤ) := rfl
    dsimp only [anchor]
    rw [he]
    simp only [slotWidth, Nat.cast_add]
    constructor
    · omega
    · constructor <;> omega

theorem BoxMargin.of_nested {g : ℕ} {base A B : HalfOpenLatticeBox 2}
    (hAB : A.IsNestedIn B) (hm : BoxMargin g base B) : BoxMargin g base A := by
  intro i
  have hh := hm i
  have hn := hAB i
  constructor <;> omega

theorem BoxMargin.nested {g : ℕ} {base A : HalfOpenLatticeBox 2} (h : BoxMargin g base A)
    (horder : ∀ i, A.lower i ≤ A.upper i) : A.IsNestedIn base := by
  intro i
  have hh := h i
  have hg := Int.natCast_nonneg g
  exact ⟨by omega, horder i, by omega⟩

/-- Simultaneous placements with exact requested side lengths and arbitrary
coordinate residues. Their mutual and forbidden-rectangle clearances, and
their literal base boundary margins, all equal the prescribed gap. -/
theorem exists_simultaneous_residue_parking {ι κ : Type*}
    (base : HalfOpenLatticeBox 2) (forbidden : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (requests : Finset κ) (size : κ → Fin 2 → ℕ) (residue : κ → Site 2)
    (Q P T M g : ℕ) (hM : 0 < M) (hforbidden : forbidden.card ≤ Q) (hrequests : requests.card ≤ P)
    (hwidth : ∀ t ∈ forbidden, ∀ i, (O t).upper i - (O t).lower i ≤ (T : ℤ))
    (hsize : ∀ k ∈ requests, ∀ i, size k i ≤ T)
    (hbase : ∀ i, (threshold Q P T M g : ℤ) ≤ base.upper i - base.lower i) :
    ∃ anchor : κ → Site 2,
      (∀ k ∈ requests, ∀ i, Int.ModEq (M : ℤ) (anchor k i) (residue k i)) ∧
      (∀ k ∈ requests, BoxMargin g base (runGeometryBox (anchor k) (size k))) ∧
      (∀ k ∈ requests, (runGeometryBox (anchor k) (size k)).IsNestedIn base) ∧
      (∀ k ∈ requests, ∀ t ∈ forbidden,
        (runGeometryBox (anchor k) (size k)).SeparatedBy (O t) (g : ℤ)) ∧
      (∀ k ∈ requests, ∀ l ∈ requests, k ≠ l →
        (runGeometryBox (anchor k) (size k)).SeparatedBy (runGeometryBox (anchor l) (size l)) (g : ℤ)) := by
  classical
  have hgood := goodSlots_card_ge base forbidden O Q P T M g hforbidden (fun t ht => hwidth t ht 0)
  have hcount : Fintype.card ↥requests ≤ (goodSlots base forbidden O Q P T M g).card := by
    simpa only [Fintype.card_coe] using hrequests.trans hgood
  obtain ⟨assign, hassign⟩ := Function.Embedding.exists_of_card_le_finset hcount
  have hassigned (k : ↥requests) : ∀ t ∈ forbidden,
      (slot base T M g (assign k).val).SeparatedBy (O t) (g : ℤ) :=
    (Finset.mem_filter.mp (hassign (Set.mem_range_self k))).2
  have hex (k : ↥requests) : ∃ anchor : Site 2,
      (∀ i, Int.ModEq (M : ℤ) (anchor i) (residue k.val i)) ∧
      (runGeometryBox anchor (size k.val)).IsNestedIn (slot base T M g (assign k).val) :=
    exists_residue_box_in_slot base T M g (assign k).val hM (size k.val) (hsize k.val k.property) (residue k.val)
  choose chosen hmod hnest using hex
  let anchor (k : κ) : Site 2 := if hk : k ∈ requests then chosen ⟨k, hk⟩ else 0
  have heq (k : κ) (hk : k ∈ requests) : anchor k = chosen ⟨k, hk⟩ := dif_pos hk
  have hmargin (k : ↥requests) : BoxMargin g base (runGeometryBox (chosen k) (size k.val)) :=
    BoxMargin.of_nested (hnest k) (slot_margin base Q P T M g hbase (assign k))
  refine ⟨anchor, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk i
    rw [heq k hk]
    exact hmod ⟨k, hk⟩ i
  · intro k hk
    rw [heq k hk]
    exact hmargin ⟨k, hk⟩
  · intro k hk
    rw [heq k hk]
    apply (hmargin ⟨k, hk⟩).nested
    intro i
    change chosen ⟨k, hk⟩ i ≤ chosen ⟨k, hk⟩ i + (size k i : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · intro k hk t ht
    rw [heq k hk]
    exact separatedBy_nested_left (hnest ⟨k, hk⟩) (hassigned ⟨k, hk⟩ t ht)
  · intro k hk l hl hkl
    rw [heq k hk, heq l hl]
    have hindex : (assign ⟨k, hk⟩).val ≠ (assign ⟨l, hl⟩).val := by
      intro he
      have hsub := assign.injective (Fin.ext he)
      exact hkl (congrArg Subtype.val hsub)
    exact separatedBy_nested_right
      (separatedBy_nested_left (hnest ⟨k, hk⟩)
        (slots_separated base T M g _ _ hindex)) (hnest ⟨l, hl⟩)



end ContinuousRectangleTilings.ParticleParking


