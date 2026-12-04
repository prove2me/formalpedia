-- Prove2me | Definitions.hex_26.hex_6b.Def_RectangleTilingsReducedWords
-- name    : RectangleTilingsReducedWords
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:00.46901+00:00
-- url     : https://prove2.me/theorems/266b7894-4641-5f56-99f6-c875d2b96665
-- title:
--   RectangleTilingsReducedWords

import Mathlib.Tactic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Init
import Definitions.hex_af.hex_94.Def_RectangleTilingsBarGroup

/-!
# Reduced-word lengths for the actual bar free product

The primary group remains `BarFreeProduct p q`, Mathlib's binary coproduct.
An explicit multiplicative equivalence transfers Mathlib's indexed-coproduct
normal form. In particular, the length below counts nonidentity syllables,
not generators in a presentation or unreduced expressions.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ReducedWords

open Monoid.CoprodI

universe u v

section IndexedLength

variable {ι : Type u} {M : ι → Type v} [∀ i, Monoid (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

/-- The number of syllables in Mathlib's unique reduced normal form. -/
def indexedLength (g : Monoid.CoprodI M) : ℕ :=
  (Word.equiv g).toList.length

@[simp] theorem word_equiv_prod (w : Word M) : Word.equiv w.prod = w :=
  Word.equiv.apply_symm_apply w

@[simp] theorem prod_word_equiv (g : Monoid.CoprodI M) : (Word.equiv g).prod = g :=
  Word.equiv.symm_apply_apply g

@[simp] theorem indexedLength_one : indexedLength (1 : Monoid.CoprodI M) = 0 := by
  change ((1 : Monoid.CoprodI M) • (Word.empty : Word M)).toList.length = 0
  simp

@[simp] theorem indexedLength_prod (w : Word M) : indexedLength w.prod = w.toList.length := by
  simp only [indexedLength, word_equiv_prod]









@[simp] theorem indexedLength_eq_zero_iff (g : Monoid.CoprodI M) :
    indexedLength g = 0 ↔ g = 1 := by
  constructor
  · intro h
    have hlist : (Word.equiv g).toList = [] := List.length_eq_zero_iff.mp h
    have hw : Word.equiv g = Word.empty := Word.ext hlist
    have hp := congrArg Word.prod hw
    simpa only [prod_word_equiv, Word.prod_empty] using hp
  · rintro rfl
    exact indexedLength_one

/-- Repeat a nonempty word with different first and last factor indices.
At every join the word is already reduced, so no cancellation is possible. -/
def cyclicRepeat {i j : ι} (w : NeWord M i j) (hij : i ≠ j) : ℕ → NeWord M i j
  | 0 => w
  | n + 1 => NeWord.append (cyclicRepeat w hij n) hij.symm w

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
@[simp] theorem cyclicRepeat_prod {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    (cyclicRepeat w hij n).prod = w.prod ^ (n + 1) := by
  induction n with
  | zero => simp [cyclicRepeat]
  | succ n ih => simp [cyclicRepeat, ih, pow_succ]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
@[simp] theorem cyclicRepeat_length {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    (cyclicRepeat w hij n).toList.length = (n + 1) * w.toList.length := by
  induction n with
  | zero => simp [cyclicRepeat]
  | succ n ih => simp [cyclicRepeat, ih, Nat.add_mul]

@[simp] theorem indexedLength_neWord_prod {i j : ι} (w : NeWord M i j) :
    indexedLength w.prod = w.toList.length :=
  indexedLength_prod w.toWord



end IndexedLength

section IndexedGroup

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_inv_length {i j : ι} (w : NeWord M i j) :
    w.inv.toList.length = w.toList.length := by
  induction w with
  | singleton => simp [NeWord.inv]
  | append w₁ hne w₂ ih₁ ih₂ => simp [NeWord.inv, ih₁, ih₂, Nat.add_comm]

@[simp] theorem indexedLength_inv (g : Monoid.CoprodI M) :
    indexedLength g⁻¹ = indexedLength g := by
  by_cases hg : g = 1
  · simp [hg]
  · have hw : Word.equiv g ≠ Word.empty := by
      intro heq
      have h := congrArg Word.prod heq
      simp only [prod_word_equiv, Word.prod_empty] at h
      exact hg h
    obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv g) hw
    have hprod : w.prod = g := by
      change w.toWord.prod = g
      rw [hw, prod_word_equiv]
    rw [← hprod, ← NeWord.inv_prod, indexedLength_neWord_prod, indexedLength_neWord_prod,
      neWord_inv_length]





end IndexedGroup

section BinaryEquivalence

variable (A B : Type u) [Group A] [Group B]

/-- Two factors indexed by booleans, compatible with Mathlib's normal form. -/
def Factor : Bool → Type u
  | false => A
  | true => B

instance factorGroup : ∀ i, Group (Factor A B i)
  | false => inferInstanceAs (Group A)
  | true => inferInstanceAs (Group B)

instance factorDecidableEq [DecidableEq A] [DecidableEq B] : ∀ i, DecidableEq (Factor A B i)
  | false => inferInstanceAs (DecidableEq A)
  | true => inferInstanceAs (DecidableEq B)

def binaryToIndexed : Monoid.Coprod A B →* Monoid.CoprodI (Factor A B) :=
  Monoid.Coprod.lift (Monoid.CoprodI.of (M := Factor A B) (i := false))
    (Monoid.CoprodI.of (M := Factor A B) (i := true))

def indexedToBinary : Monoid.CoprodI (Factor A B) →* Monoid.Coprod A B :=
  Monoid.CoprodI.lift (fun i => match i with
    | false => Monoid.Coprod.inl
    | true => Monoid.Coprod.inr)

/-- The actual binary free product and the indexed normal-form presentation
are multiplicatively equivalent, with both canonical factors preserved. -/
def binaryIndexedEquiv : Monoid.Coprod A B ≃* Monoid.CoprodI (Factor A B) where
  toFun := binaryToIndexed A B
  invFun := indexedToBinary A B
  left_inv g := by
    have h : (indexedToBinary A B).comp (binaryToIndexed A B) = MonoidHom.id _ := by
      apply Monoid.Coprod.hom_ext
      · ext a
        change indexedToBinary A B (binaryToIndexed A B (Monoid.Coprod.inl a)) = _
        rw [binaryToIndexed, Monoid.Coprod.lift_apply_inl]
        exact Monoid.CoprodI.lift_of (M := Factor A B) (i := false) _ a
      · ext b
        change indexedToBinary A B (binaryToIndexed A B (Monoid.Coprod.inr b)) = _
        rw [binaryToIndexed, Monoid.Coprod.lift_apply_inr]
        exact Monoid.CoprodI.lift_of (M := Factor A B) (i := true) _ b
    exact DFunLike.congr_fun h g
  right_inv g := by
    have h : (binaryToIndexed A B).comp (indexedToBinary A B) = MonoidHom.id _ := by
      apply Monoid.CoprodI.ext_hom
      intro i
      cases i with
      | false =>
        ext a
        change binaryToIndexed A B (indexedToBinary A B (Monoid.CoprodI.of a)) = _
        rw [indexedToBinary, Monoid.CoprodI.lift_of (i := false)]
        exact Monoid.Coprod.lift_apply_inl _ _ a
      | true =>
        ext b
        change binaryToIndexed A B (indexedToBinary A B (Monoid.CoprodI.of b)) = _
        rw [indexedToBinary, Monoid.CoprodI.lift_of (i := true)]
        exact Monoid.Coprod.lift_apply_inr _ _ b
    exact DFunLike.congr_fun h g
  map_mul' := (binaryToIndexed A B).map_mul

variable [DecidableEq A] [DecidableEq B]



def length (g : Monoid.Coprod A B) : ℕ :=
  indexedLength (binaryIndexedEquiv A B g)

@[simp] theorem length_one : length A B (1 : Monoid.Coprod A B) = 0 := by
  simp [length]







@[simp] theorem length_eq_zero_iff (g : Monoid.Coprod A B) : length A B g = 0 ↔ g = 1 := by
  rw [length, indexedLength_eq_zero_iff]
  exact (binaryIndexedEquiv A B).map_eq_one_iff



@[simp] theorem length_inv (g : Monoid.Coprod A B) : length A B g⁻¹ = length A B g := by
  simp [length]









end BinaryEquivalence
end ContinuousRectangleTilings.ReducedWords

namespace ContinuousRectangleTilings.BarFreeProduct

/-- Syllable length on the primary group already used by the bar cocycle. -/
def syllableLength {p q : ℕ} (g : BarFreeProduct p q) : ℕ :=
  ReducedWords.length (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) g

@[simp] theorem syllableLength_one {p q : ℕ} :
    syllableLength (1 : BarFreeProduct p q) = 0 := ReducedWords.length_one _ _

@[simp] theorem syllableLength_eq_zero_iff {p q : ℕ} (g : BarFreeProduct p q) :
    syllableLength g = 0 ↔ g = 1 := ReducedWords.length_eq_zero_iff _ _ g



@[simp] theorem syllableLength_inv {p q : ℕ} (g : BarFreeProduct p q) :
    syllableLength g⁻¹ = syllableLength g := ReducedWords.length_inv _ _ g









end ContinuousRectangleTilings.BarFreeProduct


