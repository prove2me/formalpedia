-- Prove2me | Definitions.hex_6b.hex_8f.Def_CapacityGap_CatalogueEnumeration
-- name    : CapacityGap_CatalogueEnumeration
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:28.695402+00:00
-- url     : https://prove2.me/theorems/6b8f4f53-7123-58df-ab67-6242cc167acf
-- title:
--   Two-coordinate Schur unranking for the deterministic channel construction
-- statement:
--   Two-coordinate Schur unranking for the deterministic channel construction.
--
--   Move coordinate zero and the chosen nonzero first-row position to the front. The complementary coordinates stay in increasing order. Reconstruct the alternating matrix from its first row, free pivot-row entries and the residual Schur complement. Entrywise alternation includes a zero diagonal even in characteristic two.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicCatalogue.lean

import Definitions.hex_ce.hex_5c.Def_CapacityGap_AlternatingMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Two-coordinate Schur unranking for the deterministic channel construction. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

 def optionPair : Option (Option (Fin n)) ≃ Fin 2 ⊕ Fin n where
  toFun
    | none => .inl 0
    | some none => .inl 1
    | some (some i) => .inr i
  invFun
    | .inl i => if i = 0 then none else some none
    | .inr i => some (some i)
  left_inv x := by rcases x with _ | (_ | i) <;> rfl
  right_inv x := by
    rcases x with i | i
    · fin_cases i <;> rfl
    · rfl

/-- Move coordinate zero and the chosen nonzero first-row position to the front.
The complementary coordinates stay in increasing order. -/
def pivotOrder (t : Fin (n+1)) : Fin (n+2) ≃ Fin 2 ⊕ Fin n :=
  (finSuccEquiv (n+1)).trans (((finSuccEquiv' t).optionCongr).trans Nonadditivity.DeterministicCatalogue.optionPair)

 def pair (a : K) : Matrix (Fin 2) (Fin 2) K := !![0, a; -a, 0]

 def topRows (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) :
    Matrix (Fin 2) (Fin n) K := ![u ∘ t.succAbove,w]

 def correction (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) :
    Matrix (Fin n) (Fin n) K := fun i j =>
      (u (t.succAbove i)*w j - w i*u (t.succAbove j)) / u t

/-- Reconstruct the alternating matrix from its first row, free pivot-row
entries and the residual Schur complement. -/
def join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n+2)) (Fin (n+2)) K :=
  let B := Nonadditivity.DeterministicCatalogue.topRows u t w
  (fromBlocks (Nonadditivity.DeterministicCatalogue.pair (u t)) B (-B.transpose) (S + Nonadditivity.DeterministicCatalogue.correction u t w)).submatrix
    (pivotOrder t) (pivotOrder t)

@[reducible]  def pairInvertible (a : K) (ha : a ≠ 0) : Invertible (Nonadditivity.DeterministicCatalogue.pair a) where
  invOf := !![0, -a⁻¹; a⁻¹, 0]
  invOf_mul_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nonadditivity.DeterministicCatalogue.pair, Matrix.mul_apply, Fin.sum_univ_two, ha]
  mul_invOf_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nonadditivity.DeterministicCatalogue.pair, Matrix.mul_apply, Fin.sum_univ_two, ha]

theorem det_join (u : Fin (n+1) → K) (t : Fin (n+1)) (ht : u t ≠ 0)
    (w : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    (join u t w S).det = (u t)^2 * S.det := by
  letI : Invertible (Nonadditivity.DeterministicCatalogue.pair (u t)) := Nonadditivity.DeterministicCatalogue.pairInvertible _ ht
  have hc : -(Nonadditivity.DeterministicCatalogue.topRows u t w).transpose * ⅟(Nonadditivity.DeterministicCatalogue.pair (u t)) * Nonadditivity.DeterministicCatalogue.topRows u t w = Nonadditivity.DeterministicCatalogue.correction u t w := by
    ext i j
    change (-(Nonadditivity.DeterministicCatalogue.topRows u t w).transpose * !![0, -(u t)⁻¹; (u t)⁻¹, 0] * Nonadditivity.DeterministicCatalogue.topRows u t w) i j = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, Nonadditivity.DeterministicCatalogue.topRows, Nonadditivity.DeterministicCatalogue.correction, div_eq_mul_inv]
    ring
  unfold join
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁, hc, add_sub_cancel_right]
  simp [Nonadditivity.DeterministicCatalogue.pair, Matrix.det_fin_two_of, pow_two]

@[simp] theorem order_zero (t : Fin (n+1)) : pivotOrder t 0 = .inl 0 := by
  simp [pivotOrder, Nonadditivity.DeterministicCatalogue.optionPair]

@[simp] theorem order_pivot (t : Fin (n+1)) : pivotOrder t t.succ = .inl 1 := by
  simp [pivotOrder, Nonadditivity.DeterministicCatalogue.optionPair]

@[simp] theorem order_rest (t : Fin (n+1)) (i : Fin n) :
    pivotOrder t (t.succAbove i).succ = .inr i := by
  simp [pivotOrder, Nonadditivity.DeterministicCatalogue.optionPair]

theorem join_first (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i : Fin (n+1)) : join u t w S 0 i.succ = u i := by
  refine Fin.succAboveCases t ?_ (fun j => ?_) i
  · simp [join, Nonadditivity.DeterministicCatalogue.pair]
  · simp [join, Nonadditivity.DeterministicCatalogue.topRows]

theorem join_free (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    join u t w S t.succ (t.succAbove i).succ = w i := by simp [join, Nonadditivity.DeterministicCatalogue.topRows]

theorem join_last (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    join u t w S (t.succAbove i).succ (t.succAbove j).succ =
      S i j + Nonadditivity.DeterministicCatalogue.correction u t w i j := by simp [join]

/-- Entrywise alternation includes a zero diagonal even in characteristic two. -/
def Alternating {ι : Type*} (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j

 theorem correction_skew (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (i j : Fin n) : Nonadditivity.DeterministicCatalogue.correction u t w j i = -Nonadditivity.DeterministicCatalogue.correction u t w i j := by
  simp only [Nonadditivity.DeterministicCatalogue.correction, div_eq_mul_inv]; ring

theorem alternating_join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    {S : Matrix (Fin n) (Fin n) K} (alt : Alternating S) : Alternating (join u t w S) := by
  constructor
  · intro i
    simp only [join, submatrix_apply]
    rcases pivotOrder t i with a|a
    · fin_cases a <;> simp [Nonadditivity.DeterministicCatalogue.pair]
    · simp [alt.1, Nonadditivity.DeterministicCatalogue.correction, mul_comm]
  · intro i j
    simp only [join, submatrix_apply]
    rcases pivotOrder t i with a|a <;> rcases pivotOrder t j with b|b
    · fin_cases a <;> fin_cases b <;> simp [Nonadditivity.DeterministicCatalogue.pair]
    · simp
    · simp
    · simp only [fromBlocks_apply₂₂, add_apply, alt.2 a b, Nonadditivity.DeterministicCatalogue.correction_skew u t w a b]
      abel

/-- Restriction after the two-coordinate Schur elimination. -/
def residual (A : Matrix (Fin (n+2)) (Fin (n+2)) K) (t : Fin (n+1)) :
    Matrix (Fin n) (Fin n) K :=
  let r := fun i : Fin n => (t.succAbove i).succ
  A.submatrix r r - Nonadditivity.DeterministicCatalogue.correction (fun i => A 0 i.succ) t (fun i => A t.succ (r i))

theorem alternating_residual {A : Matrix (Fin (n+2)) (Fin (n+2)) K} (alt : Alternating A)
    (t : Fin (n+1)) : Alternating (residual A t) := by
  constructor
  · intro i
    simp [residual, alt.1, Nonadditivity.DeterministicCatalogue.correction, mul_comm]
  · intro i j
    simp only [residual, sub_apply, submatrix_apply, alt.2 (t.succAbove i).succ (t.succAbove j).succ,
      Nonadditivity.DeterministicCatalogue.correction_skew _ t _ i j]
    abel

theorem residual_join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) : residual (join u t w S) t = S := by
  ext i j
  simp [residual, join_first, join_free, join_last]

theorem join_residual {A : Matrix (Fin (n+2)) (Fin (n+2)) K} (alt : Alternating A)
    (t : Fin (n+1)) :
    join (fun i => A 0 i.succ) t (fun i => A t.succ (t.succAbove i).succ) (residual A t) = A := by
  let B := join (fun i => A 0 i.succ) t (fun i => A t.succ (t.succAbove i).succ) (residual A t)
  have hB : Alternating B := alternating_join _ _ _ (alternating_residual alt t)
  ext i j
  change B i j = A i j
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
  · rw [hB.1, alt.1]
  · exact join_first _ _ _ _ _
  · rw [hB.2 0, alt.2 0, show B 0 x.succ = A 0 x.succ from join_first _ _ _ _ _]
  · refine Fin.succAboveCases t ?_ (fun a => ?_) x <;>
      refine Fin.succAboveCases t ?_ (fun b => ?_) y
    · rw [hB.1, alt.1]
    · exact join_free _ _ _ _ _
    · rw [hB.2 t.succ, alt.2 t.succ,
        show B t.succ (t.succAbove a).succ = _ from join_free _ _ _ _ _]
    · simp [B, join_last, residual]


/-- Nonzero first rows. The pivot used by the oracle is their first nonzero digit. -/
def Row (K : Type*) [Zero K] (n : ℕ) := {u : Fin (n+1) → K // u ≠ 0}

/-- The actual matrices indexed by the catalogue. -/
def Form (K : Type*) [Field K] (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) K // Alternating A ∧ A.det ≠ 0}

 theorem support_nonempty [DecidableEq K] (u : Row K n) :
    (Finset.univ.filter (fun i => u.val i ≠ 0)).Nonempty := by
  by_contra! h
  apply u.property
  funext i
  by_contra hi
  exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

def firstPivot [DecidableEq K] (u : Row K n) : Fin (n+1) :=
  (Finset.univ.filter (fun i => u.val i ≠ 0)).min' (Nonadditivity.DeterministicCatalogue.support_nonempty u)

theorem firstPivot_ne [DecidableEq K] (u : Row K n) : u.val (firstPivot u) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (Nonadditivity.DeterministicCatalogue.support_nonempty u))).2



 def rowOf (A : Form K (n+2)) : Row K n :=
  ⟨fun i => A.val 0 i.succ, by
    intro h
    apply A.property.2
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    exact Fin.cases (A.property.1.1 0) (fun i => congrFun h i)⟩

 def build [DecidableEq K] (u : Row K n) (w : Fin n → K) (S : Form K n) :
    Form K (n+2) :=
  ⟨join u.val (firstPivot u) w S.val, alternating_join _ _ _ S.property.1,
    by rw [det_join _ _ (firstPivot_ne u)]; exact mul_ne_zero (pow_ne_zero _ (firstPivot_ne u)) S.property.2⟩

 theorem row_build [DecidableEq K] (u : Row K n) (w : Fin n → K) (S : Form K n) :
    Nonadditivity.DeterministicCatalogue.rowOf (Nonadditivity.DeterministicCatalogue.build u w S) = u := Subtype.ext (funext (join_first _ _ _ _))

 def remainderOf [DecidableEq K] (A : Form K (n+2)) : Form K n :=
  let t := firstPivot (Nonadditivity.DeterministicCatalogue.rowOf A)
  ⟨residual A.val t, alternating_residual A.property.1 t, by
    intro he
    have hd := det_join (fun i => A.val 0 i.succ) t (firstPivot_ne (Nonadditivity.DeterministicCatalogue.rowOf A))
      (fun i => A.val t.succ (t.succAbove i).succ) (residual A.val t)
    rw [join_residual A.property.1, he, mul_zero] at hd
    exact A.property.2 hd⟩

/-- The Schur step is a bijection. The first nonzero entry fixes the pivot
uniquely, so decoding introduces no pivot multiplicity. -/
def stepEquiv [DecidableEq K] : (Row K n × (Fin n → K) × Form K n) ≃ Form K (n+2) where
  toFun q := Nonadditivity.DeterministicCatalogue.build q.1 q.2.1 q.2.2
  invFun A :=
    let t := firstPivot (Nonadditivity.DeterministicCatalogue.rowOf A)
    (Nonadditivity.DeterministicCatalogue.rowOf A, fun i => A.val t.succ (t.succAbove i).succ, Nonadditivity.DeterministicCatalogue.remainderOf A)
  left_inv := by
    rintro ⟨u,w,S⟩
    apply Prod.ext (Nonadditivity.DeterministicCatalogue.row_build u w S)
    apply Prod.ext
    · change (fun i => (Nonadditivity.DeterministicCatalogue.build u w S).val (firstPivot (Nonadditivity.DeterministicCatalogue.rowOf (Nonadditivity.DeterministicCatalogue.build u w S))).succ
          ((firstPivot (Nonadditivity.DeterministicCatalogue.rowOf (Nonadditivity.DeterministicCatalogue.build u w S))).succAbove i).succ) = w
      rw [Nonadditivity.DeterministicCatalogue.row_build]
      exact funext (join_free _ _ _ _)
    · apply Subtype.ext
      change residual (Nonadditivity.DeterministicCatalogue.build u w S).val (firstPivot (Nonadditivity.DeterministicCatalogue.rowOf (Nonadditivity.DeterministicCatalogue.build u w S))) = S.val
      rw [Nonadditivity.DeterministicCatalogue.row_build]
      exact residual_join _ _ _ _
  right_inv A := Subtype.ext (join_residual A.property.1 _)


variable (p : ℕ) [Fact p.Prime]

/-- Base-`p` coding, least significant digit first. -/
def digits (n : ℕ) : Fin (p^n) ≃ (Fin n → ZMod p) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv)

 theorem rank_zero (n : ℕ) : (digits p n).symm 0 = 0 := by
  apply Fin.ext
  change (∑ i : Fin n, (((ZMod.finEquiv p).symm (0 : ZMod p) : Fin p) : ℕ)*p^(i : ℕ)) = 0
  simp

 def nonzeroIndices (q : ℕ) [NeZero q] :
    Fin (q-1) ≃ {i : Fin q // i ≠ 0} where
  toFun i := ⟨⟨i.val+1, by have := i.isLt; omega⟩, fun he => by
    have := congrArg Fin.val he
    simp at this⟩
  invFun i := ⟨i.val.val-1, by
    have hl := i.val.isLt
    have hp : i.val.val ≠ 0 := fun h => i.property (Fin.ext h)
    omega⟩
  left_inv _ := Fin.ext (by simp)
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hp : i.val.val ≠ 0 := fun h => i.property (Fin.ext h)
    change i.val.val - 1 + 1 = i.val.val
    omega

 def rowDigits (n : ℕ) : Fin (p^(n+1)-1) ≃ Row (ZMod p) n :=
  (Nonadditivity.DeterministicCatalogue.nonzeroIndices _).trans ((digits p (n+1)).subtypeEquiv (fun _ => by
    rw [← (digits p (n+1)).symm.injective.ne_iff, Equiv.symm_apply_apply, Nonadditivity.DeterministicCatalogue.rank_zero]))

/-- The index of the first row varies fastest; the residual index varies slowest. -/
def count (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => count p h * p^(2*h) * (p^(2*h+1)-1)

 def unpack (h : ℕ) : Fin (count p (h+1)) ≃
    Fin (p^(2*h+1)-1) × Fin (p^(2*h)) × Fin (count p h) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))))

/-- Executable mixed-radix unranking and its two-sided inverse, for all even sizes. -/
def catalogue : (h : ℕ) → Fin (count p h) ≃ Form (ZMod p) (2*h)
  | 0 => {
      toFun := fun _ => ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun i => @Subsingleton.elim (Fin 1) _ _ i
      right_inv := fun _ => Subtype.ext (Matrix.ext (fun i => i.elim0)) }
  | h+1 => (Nonadditivity.DeterministicCatalogue.unpack p h).trans ((Equiv.prodCongr (Nonadditivity.DeterministicCatalogue.rowDigits p (2*h))
      (Equiv.prodCongr (digits p (2*h)) (catalogue h))).trans stepEquiv)



/-- Compatibility with the upper-triangular encoding used by the capacity proof. -/
def upper {k : ℕ} (A : Form (ZMod p) k) (ij : RandomForm.UpperPairs (Fin k)) : ZMod p :=
  A.val ij.val.1 ij.val.2

@[simp] theorem matrix_upper {k : ℕ} (A : Form (ZMod p) k) :
    ChartCore.matrix (upper p A) = A.val := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [ChartCore.matrix, upper, h]
  · simp [ChartCore.matrix, A.property.1.1]
  · simp [ChartCore.matrix, upper, h, h.not_gt, A.property.1.2 i j]

end Nonadditivity.DeterministicCatalogue


