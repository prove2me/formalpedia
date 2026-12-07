-- Prove2me | solution 1 for Nonadditivity.CatalogueSubmission.catalogue_alternating_nonsingular
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-04T22:54:36.222823+00:00
-- url     : https://prove2.me/submissions/2ade145b-79de-4689-b8f6-48e6074c274e

import Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
namespace Nonadditivity.DeterministicCatalogue

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

private def optionPair : Option (Option (Fin n)) ≃ Fin 2 ⊕ Fin n where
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
  (finSuccEquiv (n+1)).trans (((finSuccEquiv' t).optionCongr).trans optionPair)

private def pair (a : K) : Matrix (Fin 2) (Fin 2) K := !![0, a; -a, 0]

private def topRows (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) :
    Matrix (Fin 2) (Fin n) K := ![u ∘ t.succAbove,w]

private def correction (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) :
    Matrix (Fin n) (Fin n) K := fun i j =>
      (u (t.succAbove i)*w j - w i*u (t.succAbove j)) / u t

/-- Reconstruct the alternating matrix from its first row, free pivot-row
entries and the residual Schur complement. -/
def join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n+2)) (Fin (n+2)) K :=
  let B := topRows u t w
  (fromBlocks (pair (u t)) B (-B.transpose) (S + correction u t w)).submatrix
    (pivotOrder t) (pivotOrder t)

@[reducible] private def pairInvertible (a : K) (ha : a ≠ 0) : Invertible (pair a) where
  invOf := !![0, -a⁻¹; a⁻¹, 0]
  invOf_mul_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pair, Matrix.mul_apply, Fin.sum_univ_two, ha]
  mul_invOf_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pair, Matrix.mul_apply, Fin.sum_univ_two, ha]

theorem det_join (u : Fin (n+1) → K) (t : Fin (n+1)) (ht : u t ≠ 0)
    (w : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    (join u t w S).det = (u t)^2 * S.det := by
  letI : Invertible (pair (u t)) := pairInvertible _ ht
  have hc : -(topRows u t w).transpose * ⅟(pair (u t)) * topRows u t w = correction u t w := by
    ext i j
    change (-(topRows u t w).transpose * !![0, -(u t)⁻¹; (u t)⁻¹, 0] * topRows u t w) i j = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, topRows, correction, div_eq_mul_inv]
    ring
  unfold join
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁, hc, add_sub_cancel_right]
  simp [pair, Matrix.det_fin_two_of, pow_two]

@[simp] theorem order_zero (t : Fin (n+1)) : pivotOrder t 0 = .inl 0 := by
  simp [pivotOrder, optionPair]

@[simp] theorem order_pivot (t : Fin (n+1)) : pivotOrder t t.succ = .inl 1 := by
  simp [pivotOrder, optionPair]

@[simp] theorem order_rest (t : Fin (n+1)) (i : Fin n) :
    pivotOrder t (t.succAbove i).succ = .inr i := by
  simp [pivotOrder, optionPair]

theorem join_first (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i : Fin (n+1)) : join u t w S 0 i.succ = u i := by
  refine Fin.succAboveCases t ?_ (fun j => ?_) i
  · simp [join, pair]
  · simp [join, topRows]

theorem join_free (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    join u t w S t.succ (t.succAbove i).succ = w i := by simp [join, topRows]

theorem join_last (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    join u t w S (t.succAbove i).succ (t.succAbove j).succ =
      S i j + correction u t w i j := by simp [join]

/-- Entrywise alternation includes a zero diagonal even in characteristic two. -/
def Alternating {ι : Type*} (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j

private theorem correction_skew (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (i j : Fin n) : correction u t w j i = -correction u t w i j := by
  simp only [correction, div_eq_mul_inv]; ring

theorem alternating_join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    {S : Matrix (Fin n) (Fin n) K} (alt : Alternating S) : Alternating (join u t w S) := by
  constructor
  · intro i
    simp only [join, submatrix_apply]
    rcases pivotOrder t i with a|a
    · fin_cases a <;> simp [pair]
    · simp [alt.1, correction, mul_comm]
  · intro i j
    simp only [join, submatrix_apply]
    rcases pivotOrder t i with a|a <;> rcases pivotOrder t j with b|b
    · fin_cases a <;> fin_cases b <;> simp [pair]
    · simp
    · simp
    · simp only [fromBlocks_apply₂₂, add_apply, alt.2 a b, correction_skew u t w a b]
      abel

/-- Restriction after the two-coordinate Schur elimination. -/
def residual (A : Matrix (Fin (n+2)) (Fin (n+2)) K) (t : Fin (n+1)) :
    Matrix (Fin n) (Fin n) K :=
  let r := fun i : Fin n => (t.succAbove i).succ
  A.submatrix r r - correction (fun i => A 0 i.succ) t (fun i => A t.succ (r i))

theorem alternating_residual {A : Matrix (Fin (n+2)) (Fin (n+2)) K} (alt : Alternating A)
    (t : Fin (n+1)) : Alternating (residual A t) := by
  constructor
  · intro i
    simp [residual, alt.1, correction, mul_comm]
  · intro i j
    simp only [residual, sub_apply, submatrix_apply, alt.2 (t.succAbove i).succ (t.succAbove j).succ,
      correction_skew _ t _ i j]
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

private theorem support_nonempty [DecidableEq K] (u : Row K n) :
    (Finset.univ.filter (fun i => u.val i ≠ 0)).Nonempty := by
  by_contra! h
  apply u.property
  funext i
  by_contra hi
  exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

def firstPivot [DecidableEq K] (u : Row K n) : Fin (n+1) :=
  (Finset.univ.filter (fun i => u.val i ≠ 0)).min' (support_nonempty u)

theorem firstPivot_ne [DecidableEq K] (u : Row K n) : u.val (firstPivot u) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (support_nonempty u))).2

theorem firstPivot_le [DecidableEq K] (u : Row K n) (i : Fin (n+1)) (hi : u.val i ≠ 0) :
    firstPivot u ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

private def rowOf (A : Form K (n+2)) : Row K n :=
  ⟨fun i => A.val 0 i.succ, by
    intro h
    apply A.property.2
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    exact Fin.cases (A.property.1.1 0) (fun i => congrFun h i)⟩

private def build [DecidableEq K] (u : Row K n) (w : Fin n → K) (S : Form K n) :
    Form K (n+2) :=
  ⟨join u.val (firstPivot u) w S.val, alternating_join _ _ _ S.property.1,
    by rw [det_join _ _ (firstPivot_ne u)]; exact mul_ne_zero (pow_ne_zero _ (firstPivot_ne u)) S.property.2⟩

private theorem row_build [DecidableEq K] (u : Row K n) (w : Fin n → K) (S : Form K n) :
    rowOf (build u w S) = u := Subtype.ext (funext (join_first _ _ _ _))

private def remainderOf [DecidableEq K] (A : Form K (n+2)) : Form K n :=
  let t := firstPivot (rowOf A)
  ⟨residual A.val t, alternating_residual A.property.1 t, by
    intro he
    have hd := det_join (fun i => A.val 0 i.succ) t (firstPivot_ne (rowOf A))
      (fun i => A.val t.succ (t.succAbove i).succ) (residual A.val t)
    rw [join_residual A.property.1, he, mul_zero] at hd
    exact A.property.2 hd⟩

/-- The Schur step is a bijection. The first nonzero entry fixes the pivot
uniquely, so decoding introduces no pivot multiplicity. -/
def stepEquiv [DecidableEq K] : (Row K n × (Fin n → K) × Form K n) ≃ Form K (n+2) where
  toFun q := build q.1 q.2.1 q.2.2
  invFun A :=
    let t := firstPivot (rowOf A)
    (rowOf A, fun i => A.val t.succ (t.succAbove i).succ, remainderOf A)
  left_inv := by
    rintro ⟨u,w,S⟩
    apply Prod.ext (row_build u w S)
    apply Prod.ext
    · change (fun i => (build u w S).val (firstPivot (rowOf (build u w S))).succ
          ((firstPivot (rowOf (build u w S))).succAbove i).succ) = w
      rw [row_build]
      exact funext (join_free _ _ _ _)
    · apply Subtype.ext
      change residual (build u w S).val (firstPivot (rowOf (build u w S))) = S.val
      rw [row_build]
      exact residual_join _ _ _ _
  right_inv A := Subtype.ext (join_residual A.property.1 _)


variable (p : ℕ) [Fact p.Prime]

/-- Base-`p` coding, least significant digit first. -/
def digits (n : ℕ) : Fin (p^n) ≃ (Fin n → ZMod p) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv)

private theorem rank_zero (n : ℕ) : (digits p n).symm 0 = 0 := by
  apply Fin.ext
  change (∑ i : Fin n, (((ZMod.finEquiv p).symm (0 : ZMod p) : Fin p) : ℕ)*p^(i : ℕ)) = 0
  simp

private def nonzeroIndices (q : ℕ) [NeZero q] :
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
  (nonzeroIndices _).trans ((digits p (n+1)).subtypeEquiv (fun _ => by
    rw [← (digits p (n+1)).symm.injective.ne_iff, Equiv.symm_apply_apply, rank_zero]))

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
  | h+1 => (unpack p h).trans ((Equiv.prodCongr (rowDigits p (2*h))
      (Equiv.prodCongr (digits p (2*h)) (catalogue h))).trans stepEquiv)

/-- Every nonsingular alternating matrix occurs exactly once per catalogue. -/
theorem unique_index (h : ℕ) (A : Form (ZMod p) (2*h)) :
    ∃! i, catalogue p h i = A := (catalogue p h).bijective.existsUnique A

end Nonadditivity.DeterministicCatalogue
namespace Nonadditivity.DeterministicCatalogue

open Matrix

def period (p h : ℕ) : ℕ := 2*h*count p h

/-- The logarithmic search bound includes every eligible positive width for odd primes. -/
def halfWidth (p H : ℕ) : ℕ :=
  Nat.findGreatest (fun h => period p h ≤ (2*H).sqrt) (Nat.log 2 (2*H)+1)

theorem width_fits (p H : ℕ) : period p (halfWidth p H) ≤ (2*H).sqrt :=
  Nat.findGreatest_spec (P := fun h => period p h ≤ (2*H).sqrt) (m := 0) (Nat.zero_le _) (by simp [period])

theorem count_lower (p : ℕ) (hp : 3 ≤ p) (h : ℕ) : 2^h ≤ count p h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hp' : p ≤ p^(2*h+1) := le_self_pow₀ (by omega) (by omega)
    have hpow : 1 ≤ p^(2*h) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul ih hpow
    rw [Nat.mul_one] at hmul
    exact (pow_succ 2 h).le.trans (Nat.mul_le_mul hmul (by omega))

theorem width_maximal {p H h : ℕ} (hp : 3 ≤ p) (hh : period p h ≤ (2*H).sqrt) :
    h ≤ halfWidth p H := by
  apply Nat.le_findGreatest (P := fun x => period p x ≤ (2*H).sqrt) _ hh
  by_cases hz : h = 0
  · simp [hz]
  · have ha : count p h ≤ period p h := by
      unfold period
      simpa using Nat.mul_le_mul_right (count p h) (show 1 ≤ 2*h by omega)
    have he := Nat.le_log_of_pow_le (b := 2) (by decide)
      ((count_lower p hp h).trans (ha.trans (hh.trans (Nat.sqrt_le_self _))))
    omega

/-- Every prescribed catalogue width eventually fits. -/
theorem width_eventually {p H h : ℕ} (hp : 3 ≤ p) (large : (period p h)^2 ≤ 2*H) :
    h ≤ halfWidth p H := width_maximal hp (Nat.le_sqrt'.2 large)

def copies (p H : ℕ) : ℕ := H / (halfWidth p H * count p (halfWidth p H))

def paddingPairs (p H : ℕ) : ℕ := H % (halfWidth p H * count p (halfWidth p H))

theorem size (p H : ℕ) :
    copies p H * count p (halfWidth p H) * (2 * halfWidth p H) + paddingPairs p H*2 = 2*H := by
  have ha := Nat.div_add_mod H (halfWidth p H * count p (halfWidth p H))
  dsimp [copies, paddingPairs]
  linear_combination 2*ha

theorem padding_lt {p H : ℕ} (h : 0 < halfWidth p H * count p (halfWidth p H)) :
    2 * paddingPairs p H < period p (halfWidth p H) := by
  have he := Nat.mod_lt H h
  unfold paddingPairs period
  nlinarith

abbrev Key (p h q f : ℕ) :=
  (Fin (2*h) × (Fin q × Fin (count p h))) ⊕ (Fin 2 × Fin f)

private def flatKey (p h q f : ℕ) :
    Key p h q f ≃ Fin (q*count p h*(2*h) + f*2) :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans ((Equiv.prodCongr finProdFinEquiv
    (Equiv.refl _)).trans finProdFinEquiv))
    ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Natural coordinate order: cycle, catalogue rank, local coordinate; then padding pairs. -/
def site (p H : ℕ) : Fin (2*H) ≃ Key p (halfWidth p H) (copies p H) (paddingPairs p H) :=
  ((flatKey _ _ _ _).trans (finCongr (size p H))).symm

variable (p : ℕ) [Fact p.Prime]

private def pad : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private theorem pad_alt : Alternating (pad p) := by
  constructor
  · intro i; fin_cases i <;> simp [pad]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [pad]

private theorem pad_det : (pad p).det = 1 := by simp [pad, det_fin_two_of]

/-- The two-site padding block in the orientation of the entry oracle. -/
def paddingForm : Form (ZMod p) 2 :=
  ⟨pad p, pad_alt p, by rw [pad_det]; exact one_ne_zero⟩

private def blocks (h q f : ℕ) : Matrix (Key p h q f) (Key p h q f) (ZMod p) :=
  fromBlocks (blockDiagonal fun id : Fin q × Fin (count p h) => (catalogue p h id.2).val)
    0 0 (blockDiagonal fun _ : Fin f => pad p)

private theorem diagonal_alt {K ι κ : Type*} [Field K] [DecidableEq κ]
    (M : κ → Matrix ι ι K) (hM : ∀ i, Alternating (M i)) :
    Alternating (blockDiagonal M) := by
  constructor
  · rintro ⟨i,k⟩
    exact (blockDiagonal_apply_eq _ _ _ _).trans ((hM k).1 i)
  · rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases he : k = l
    · subst l; simp [(hM k).2 i j]
    · simp [blockDiagonal_apply', he, Ne.symm he]

private theorem blocks_alt (h q f : ℕ) : Alternating (blocks p h q f) := by
  have h₁ := diagonal_alt (fun i : Fin q × Fin (count p h) => (catalogue p h i.2).val)
    (fun i => (catalogue p h i.2).property.1)
  have h₂ := diagonal_alt (fun _ : Fin f => pad p) (fun _ => pad_alt p)
  constructor
  · rintro (i|i)
    · exact h₁.1 i
    · exact h₂.1 i
  · rintro (i|i) (j|j)
    · exact h₁.2 i j
    · simp [blocks]
    · simp [blocks]
    · exact h₂.2 i j

private theorem blocks_nonsingular (h q f : ℕ) : (blocks p h q f).det ≠ 0 := by
  rw [blocks, det_fromBlocks_zero₂₁, det_blockDiagonal, det_blockDiagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (catalogue p h i.2).property.2))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => by simp [pad_det]))

/-- The ambient form in dimension `2*H`. The subtype certifies its alternation
and nonsingularity, including when all sites are padding. -/
def ambient (H : ℕ) : Form (ZMod p) (2*H) :=
  let M := blocks p (halfWidth p H) (copies p H) (paddingPairs p H)
  ⟨M.submatrix (site p H) (site p H),
    ⟨fun i => (blocks_alt p _ _ _).1 (site p H i),
     fun i j => (blocks_alt p _ _ _).2 (site p H i) (site p H j)⟩,
    by rw [det_submatrix_equiv_self]; exact blocks_nonsingular p _ _ _⟩


end Nonadditivity.DeterministicCatalogue

namespace Nonadditivity.CatalogueBridge
theorem count_eq (p h : ℕ) : CatalogueSubmission.count p h = DeterministicCatalogue.count p h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [CatalogueSubmission.count, DeterministicCatalogue.count, ih]

theorem period_eq (p h : ℕ) : CatalogueSubmission.period p h = DeterministicCatalogue.period p h := by
  rw [CatalogueSubmission.period,DeterministicCatalogue.period,count_eq]

theorem halfWidth_eq (p H : ℕ) : CatalogueSubmission.halfWidth p H = DeterministicCatalogue.halfWidth p H := by
  unfold CatalogueSubmission.halfWidth DeterministicCatalogue.halfWidth
  simp only [period_eq]

theorem copies_eq (p H : ℕ) : CatalogueSubmission.copies p H = DeterministicCatalogue.copies p H := by
  simp only [CatalogueSubmission.copies,DeterministicCatalogue.copies,halfWidth_eq,count_eq]

theorem paddingPairs_eq (p H : ℕ) : CatalogueSubmission.paddingPairs p H = DeterministicCatalogue.paddingPairs p H := by
  simp only [CatalogueSubmission.paddingPairs,DeterministicCatalogue.paddingPairs,halfWidth_eq,count_eq]


namespace S
open private unpack rowDigits from Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
abbrev unrank := @unpack
abbrev row := @rowDigits
end S
namespace D
abbrev unrank := @DeterministicCatalogue.unpack
abbrev row := @DeterministicCatalogue.rowDigits
end D

variable (p : ℕ) [Fact p.Prime]
theorem matrixAt_eq : ∀ (h : ℕ) (i : Fin (CatalogueSubmission.count p h))
    (j : Fin (DeterministicCatalogue.count p h)), i.val = j.val →
    CatalogueSubmission.matrixAt p h i = (DeterministicCatalogue.catalogue p h j).val := by
  intro h
  induction h with
  | zero => intros; rfl
  | succ h ih =>
    intro i j hij
    let a := S.unrank p h i
    let b := D.unrank p h j
    have h₁ : a.1 = b.1 := Fin.ext (congrArg (fun x => x % (p^(2*h+1)-1)) hij)
    have h₂ : a.2.1 = b.2.1 := Fin.ext (congrArg (fun x => x / (p^(2*h+1)-1) % p^(2*h)) hij)
    have h₃ : a.2.2.val = b.2.2.val := congrArg (fun x => x / (p^(2*h+1)-1) / p^(2*h)) hij
    change CatalogueSubmission.join (S.row p (2*h) a.1).val _ (CatalogueSubmission.digits p (2*h) a.2.1)
      (CatalogueSubmission.matrixAt p h a.2.2) = _
    have step := ih a.2.2 b.2.2 h₃
    rw [step]
    change CatalogueSubmission.join (S.row p (2*h) a.1).val (CatalogueSubmission.firstPivot (S.row p (2*h) a.1))
      (CatalogueSubmission.digits p (2*h) a.2.1) _ =
      DeterministicCatalogue.join (D.row p (2*h) b.1).val (DeterministicCatalogue.firstPivot (D.row p (2*h) b.1))
      (DeterministicCatalogue.digits p (2*h) b.2.1) _
    rw [h₁,h₂]
    rfl


private def assemble (m h c q f : ℕ) (hm : q*c*(2*h)+f*2=m)
    (table : Fin c → Matrix (Fin (2*h)) (Fin (2*h)) (ZMod p)) :
    Matrix (Fin m) (Fin m) (ZMod p) :=
  let e : (Fin (2*h) × (Fin q × Fin c)) ⊕ (Fin 2 × Fin f) ≃ Fin (q*c*(2*h)+f*2) :=
    ((Equiv.sumCongr ((Equiv.prodComm _ _).trans ((Equiv.prodCongr finProdFinEquiv
      (Equiv.refl _)).trans finProdFinEquiv))
      ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv)
  let s := (e.trans (finCongr hm)).symm
  let M := Matrix.fromBlocks (Matrix.blockDiagonal fun i : Fin q × Fin c => table i.2)
      0 0 (Matrix.blockDiagonal fun _ : Fin f => (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) (ZMod p)))
  M.submatrix s s

private theorem assemble_eq {m h c q f h' c' q' f' : ℕ}
    (hh : h=h') (hc : c=c') (hq : q=q') (hf : f=f') (hm : q*c*(2*h)+f*2=m)
    (hm' : q'*c'*(2*h')+f'*2=m)
    (left : Fin c → Matrix (Fin (2*h)) (Fin (2*h)) (ZMod p))
    (right : Fin c' → Matrix (Fin (2*h')) (Fin (2*h')) (ZMod p))
    (entries : ∀ i j, i.val=j.val → HEq (left i) (right j)) :
    assemble p m h c q f hm left = assemble p m h' c' q' f' hm' right := by
  subst h'; subst c'; subst q'; subst f'
  have ht : left = right := funext (fun i => eq_of_heq (entries i i rfl))
  rw [ht]

private theorem heq_matrixAt (h h' : ℕ) (hh : h = h') (i : Fin (CatalogueSubmission.count p h))
    (j : Fin (DeterministicCatalogue.count p h')) (hij : i.val=j.val) :
    HEq (CatalogueSubmission.matrixAt p h i) (DeterministicCatalogue.catalogue p h' j).val := by
  subst h'
  exact heq_of_eq (matrixAt_eq p h i j hij)

theorem ambient_eq (H : ℕ) : CatalogueSubmission.ambient p H =
    (DeterministicCatalogue.ambient p H).val := by
  let h := CatalogueSubmission.halfWidth p H
  let h' := DeterministicCatalogue.halfWidth p H
  change assemble p (2*H) h (CatalogueSubmission.count p h) _ _ (CatalogueSubmission.size p H)
    (CatalogueSubmission.matrixAt p h) =
    assemble p (2*H) h' (DeterministicCatalogue.count p h') _ _ (DeterministicCatalogue.size p H)
    (fun j => (DeterministicCatalogue.catalogue p h' j).val)
  have hh : h = h' := halfWidth_eq p H
  apply assemble_eq p hh ((count_eq p h).trans (congrArg _ hh))
    (copies_eq p H) (paddingPairs_eq p H)
  exact heq_matrixAt p h h' hh



end Nonadditivity.CatalogueBridge

open Nonadditivity.CatalogueSubmission
theorem solution (p H : ℕ) [Fact p.Prime] :
    (∀ i, ambient p H i i = 0) ∧
    (∀ i j, ambient p H i j = -ambient p H j i) ∧
    (ambient p H).det ≠ 0 := by
  rw [Nonadditivity.CatalogueBridge.ambient_eq]
  exact ⟨(Nonadditivity.DeterministicCatalogue.ambient p H).property.1.1,
    fun i j => (Nonadditivity.DeterministicCatalogue.ambient p H).property.1.2 j i,
    (Nonadditivity.DeterministicCatalogue.ambient p H).property.2⟩
