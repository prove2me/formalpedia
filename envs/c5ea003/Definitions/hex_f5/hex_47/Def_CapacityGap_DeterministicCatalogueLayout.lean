-- Prove2me | Definitions.hex_f5.hex_47.Def_CapacityGap_DeterministicCatalogueLayout
-- name    : CapacityGap_DeterministicCatalogueLayout
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:50.585323+00:00
-- url     : https://prove2.me/theorems/f54726a6-ad63-54bb-ac51-3c2777f4c59e
-- title:
--   Placement of complete catalogues in the ambient alternating matrix
-- statement:
--   Placement of complete catalogues in the ambient alternating matrix.
--   The half-dimension `H` is used so that the padding consists of complete pairs.
--
--   The logarithmic search bound includes every eligible positive width for odd primes. Natural coordinate order: cycle, catalogue rank, local coordinate; then padding pairs. The two-site padding block in the orientation of the entry oracle.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicCatalogueLayout.lean

import Definitions.hex_6b.hex_8f.Def_CapacityGap_CatalogueEnumeration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Placement of complete catalogues in the ambient alternating matrix.
The half-dimension `H` is used so that the padding consists of complete pairs. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix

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

 def flatKey (p h q f : ℕ) :
    Key p h q f ≃ Fin (q*count p h*(2*h) + f*2) :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans ((Equiv.prodCongr finProdFinEquiv
    (Equiv.refl _)).trans finProdFinEquiv))
    ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Natural coordinate order: cycle, catalogue rank, local coordinate; then padding pairs. -/
def site (p H : ℕ) : Fin (2*H) ≃ Key p (halfWidth p H) (copies p H) (paddingPairs p H) :=
  ((Nonadditivity.DeterministicCatalogue.flatKey _ _ _ _).trans (finCongr (size p H))).symm

variable (p : ℕ) [Fact p.Prime]

 def pad : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

 theorem pad_alt : Alternating (Nonadditivity.DeterministicCatalogue.pad p) := by
  constructor
  · intro i; fin_cases i <;> simp [Nonadditivity.DeterministicCatalogue.pad]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Nonadditivity.DeterministicCatalogue.pad]

 theorem pad_det : (Nonadditivity.DeterministicCatalogue.pad p).det = 1 := by simp [Nonadditivity.DeterministicCatalogue.pad, det_fin_two_of]

/-- The two-site padding block in the orientation of the entry oracle. -/
def paddingForm : Form (ZMod p) 2 :=
  ⟨Nonadditivity.DeterministicCatalogue.pad p, Nonadditivity.DeterministicCatalogue.pad_alt p, by rw [Nonadditivity.DeterministicCatalogue.pad_det]; exact one_ne_zero⟩

 def blocks (h q f : ℕ) : Matrix (Key p h q f) (Key p h q f) (ZMod p) :=
  fromBlocks (blockDiagonal fun id : Fin q × Fin (count p h) => (catalogue p h id.2).val)
    0 0 (blockDiagonal fun _ : Fin f => Nonadditivity.DeterministicCatalogue.pad p)

 theorem diagonal_alt {K ι κ : Type*} [Field K] [DecidableEq κ]
    (M : κ → Matrix ι ι K) (hM : ∀ i, Alternating (M i)) :
    Alternating (blockDiagonal M) := by
  constructor
  · rintro ⟨i,k⟩
    exact (blockDiagonal_apply_eq _ _ _ _).trans ((hM k).1 i)
  · rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases he : k = l
    · subst l; simp [(hM k).2 i j]
    · simp [blockDiagonal_apply', he, Ne.symm he]

 theorem blocks_alt (h q f : ℕ) : Alternating (Nonadditivity.DeterministicCatalogue.blocks p h q f) := by
  have h₁ := Nonadditivity.DeterministicCatalogue.diagonal_alt (fun i : Fin q × Fin (count p h) => (catalogue p h i.2).val)
    (fun i => (catalogue p h i.2).property.1)
  have h₂ := Nonadditivity.DeterministicCatalogue.diagonal_alt (fun _ : Fin f => Nonadditivity.DeterministicCatalogue.pad p) (fun _ => Nonadditivity.DeterministicCatalogue.pad_alt p)
  constructor
  · rintro (i|i)
    · exact h₁.1 i
    · exact h₂.1 i
  · rintro (i|i) (j|j)
    · exact h₁.2 i j
    · simp [Nonadditivity.DeterministicCatalogue.blocks]
    · simp [Nonadditivity.DeterministicCatalogue.blocks]
    · exact h₂.2 i j

 theorem blocks_nonsingular (h q f : ℕ) : (Nonadditivity.DeterministicCatalogue.blocks p h q f).det ≠ 0 := by
  rw [Nonadditivity.DeterministicCatalogue.blocks, det_fromBlocks_zero₂₁, det_blockDiagonal, det_blockDiagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (catalogue p h i.2).property.2))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => by simp [Nonadditivity.DeterministicCatalogue.pad_det]))

/-- The ambient form in dimension `2*H`. The subtype certifies its alternation
and nonsingularity, including when all sites are padding. -/
def ambient (H : ℕ) : Form (ZMod p) (2*H) :=
  let M := Nonadditivity.DeterministicCatalogue.blocks p (halfWidth p H) (copies p H) (paddingPairs p H)
  ⟨M.submatrix (site p H) (site p H),
    ⟨fun i => (Nonadditivity.DeterministicCatalogue.blocks_alt p _ _ _).1 (site p H i),
     fun i j => (Nonadditivity.DeterministicCatalogue.blocks_alt p _ _ _).2 (site p H i) (site p H j)⟩,
    by rw [det_submatrix_equiv_self]; exact Nonadditivity.DeterministicCatalogue.blocks_nonsingular p _ _ _⟩












end Nonadditivity.DeterministicCatalogue


