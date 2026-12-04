-- Prove2me | Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
-- name    : CapacityGap_DeterministicCatalogue
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-03T23:43:43.247741+00:00
-- url     : https://prove2.me/theorems/e9e1d50d-0711-560e-bf0c-8210969188ba
-- title:
--   Deterministic catalogue of alternating matrices
-- statement:
--   For a prime $p$ and even size $2H$, this construction enumerates every nonsingular alternating block of the selected width in a fixed order. It repeats that catalogue as many times as the dimension allows, then fills the remaining coordinates with two-dimensional alternating blocks. The matrix, its ordering and the size threshold depend only on $p$ and $H$.
-- source:
--   Supplemental Material, deterministic catalogue and size threshold. https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicCatalogue.lean ; https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicCatalogueLayout.lean ; https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicCatalogueBounds.lean

import Mathlib
namespace Nonadditivity.CatalogueSubmission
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
def Row (K : Type*) [Zero K] (n : ℕ) := {u : Fin (n+1) → K // u ≠ 0}
private theorem support_nonempty [DecidableEq K] (u : Row K n) :
    (Finset.univ.filter (fun i => u.val i ≠ 0)).Nonempty := by
  by_contra! h
  apply u.property
  funext i
  by_contra hi
  exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

def firstPivot [DecidableEq K] (u : Row K n) : Fin (n+1) :=
  (Finset.univ.filter (fun i => u.val i ≠ 0)).min' (support_nonempty u)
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

private def rowDigits (n : ℕ) : Fin (p^(n+1)-1) ≃ Row (ZMod p) n :=
  (nonzeroIndices _).trans ((digits p (n+1)).subtypeEquiv (fun _ => by
    rw [← (digits p (n+1)).symm.injective.ne_iff, Equiv.symm_apply_apply, rank_zero]))

/-- The index of the first row varies fastest; the residual index varies slowest. -/
def count (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => count p h * p^(2*h) * (p^(2*h+1)-1)

private def unpack (h : ℕ) : Fin (count p (h+1)) ≃
    Fin (p^(2*h+1)-1) × Fin (p^(2*h)) × Fin (count p h) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))))


/-- The mixed-radix index fixes the first row, free pivot row, and smaller residual matrix. -/
def matrixAt : (h : ℕ) → Fin (count p h) → Matrix (Fin (2*h)) (Fin (2*h)) (ZMod p)
  | 0, _ => 0
  | h+1, k =>
    let q := unpack p h k
    let u := rowDigits p (2*h) q.1
    join u.val (firstPivot u) (digits p (2*h) q.2.1) (matrixAt h q.2.2)

def period (p h : ℕ) : ℕ := 2*h*count p h

/-- The logarithmic search bound includes every eligible positive width for odd primes. -/
def halfWidth (p H : ℕ) : ℕ :=
  Nat.findGreatest (fun h => period p h ≤ (2*H).sqrt) (Nat.log 2 (2*H)+1)

def copies (p H : ℕ) : ℕ := H / (halfWidth p H * count p (halfWidth p H))

def paddingPairs (p H : ℕ) : ℕ := H % (halfWidth p H * count p (halfWidth p H))

theorem size (p H : ℕ) :
    copies p H * count p (halfWidth p H) * (2 * halfWidth p H) + paddingPairs p H*2 = 2*H := by
  have ha := Nat.div_add_mod H (halfWidth p H * count p (halfWidth p H))
  dsimp [copies, paddingPairs]
  linear_combination 2*ha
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

/-- The catalogue repeats in rank order and is followed by two-site padding blocks. -/
def ambient (H : ℕ) : Matrix (Fin (2*H)) (Fin (2*H)) (ZMod p) :=
  let h := halfWidth p H
  let M : Matrix (Key p h (copies p H) (paddingPairs p H))
      (Key p h (copies p H) (paddingPairs p H)) (ZMod p) :=
    fromBlocks (blockDiagonal fun i : Fin (copies p H) × Fin (count p h) => matrixAt p h i.2)
      0 0 (blockDiagonal fun _ : Fin (paddingPairs p H) => pad p)
  M.submatrix (site p H) (site p H)

def thresholdSize (p : ℕ) := (period p (p^4096))^2

end Nonadditivity.CatalogueSubmission


