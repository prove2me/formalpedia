-- Prove2me | solution 1 for Nonadditivity.DeterministicEntropy.pairedTensor_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:16:04.802758+00:00
-- url     : https://prove2.me/submissions/a3495cae-258d-4bdf-94e0-37b4d572202c

import Definitions.hex_0a.hex_07.Def_CapacityGap_DeterministicEntropyMoment
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two-copy Weyl estimate for a list of different local forms. Each block
has its own Weyl table, and the single input density matrix is arbitrary. -/
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate
namespace Nonadditivity.DeterministicEntropy

variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d]





private theorem pairedTensor_mul (A B : ι → Matrix (d × d) (d × d) ℂ) :
    pairedTensor (fun j => A j * B j) = pairedTensor A * pairedTensor B := by
  classical
  ext x y : 1
  simp only [pairedTensor, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    ← Finset.prod_mul_distrib]
  exact (Equiv.arrowProdEquivProdArrow ι (fun _ => d) (fun _ => d)).sum_comp
    (fun z => ∏ j, A j (x.1 j, x.2 j) (z.1 j, z.2 j) * B j (z.1 j, z.2 j) (y.1 j, y.2 j))

variable [DecidableEq d]

omit [Fintype d] [DecidableEq ι] in
private theorem pairedTensor_diagonal (f : ι → d × d → ℂ) :
    pairedTensor (fun j => Matrix.diagonal (f j)) =
      Matrix.diagonal (fun x => ∏ j, f j (x.1 j, x.2 j)) := by
  classical
  ext x y : 1
  simp only [pairedTensor, Matrix.of_apply, Matrix.diagonal_apply, Fintype.prod_ite_zero]
  have heq : (∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j)) ↔ x = y := by
    constructor
    · intro h
      exact Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))
    · rintro rfl j
      rfl
  simp only [heq]

omit [Fintype d] [DecidableEq ι] in
private theorem pairedTensor_one :
    pairedTensor (fun _ : ι => (1 : Matrix (d × d) (d × d) ℂ)) = 1 := by
  simp only [← Matrix.diagonal_one, pairedTensor_diagonal, Finset.prod_const_one]

omit [Fintype d] [DecidableEq ι] [DecidableEq d] in
private theorem pairedTensor_star (A : ι → Matrix (d × d) (d × d) ℂ) :
    pairedTensor (fun j => star (A j)) = star (pairedTensor A) := by
  ext x y : 1
  simp [pairedTensor, star_prod]

private theorem pairedTensor_unitary (U : ι → Matrix (d × d) (d × d) ℂ)
    (hU : ∀ j, U j ∈ unitary _) : pairedTensor U ∈ unitary _ := by
  rw [Unitary.mem_iff]
  have eqs j := Unitary.mem_iff.mp (hU j)
  rw [← pairedTensor_star, ← pairedTensor_mul, ← pairedTensor_mul]
  simp only [fun j => (eqs j).1, fun j => (eqs j).2, pairedTensor_one, and_self]

open scoped Matrix.Norms.L2Operator ComplexOrder







end Nonadditivity.DeterministicEntropy

end

/-! The two-copy Weyl estimate for a list of different local forms. Each block
has its own Weyl table, and the single input density matrix is arbitrary. -/

open scoped Matrix Kronecker BigOperators ComplexConjugate
open Nonadditivity
open Nonadditivity.DeterministicEntropy

variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d]







variable [DecidableEq d]









open scoped Matrix.Norms.L2Operator ComplexOrder

theorem solution (A : ι → Matrix (d × d) (d × d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) : ‖pairedTensor A‖ ≤ ∏ j, ‖A j‖ := by
  classical
  let U (j : ι) := ((hA j).eigenvectorUnitary : Matrix (d × d) (d × d) ℂ)
  let f (j : ι) : d × d → ℂ := RCLike.ofReal ∘ (hA j).eigenvalues
  have hU j : U j ∈ unitary _ := (hA j).eigenvectorUnitary.property
  have spec j : A j = U j * Matrix.diagonal (f j) * star (U j) := by
    simpa only [Unitary.conjStarAlgAut_apply] using (hA j).spectral_theorem
  have hnorm j : ‖A j‖ = ‖f j‖ := by
    rw [spec j, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hU j)),
      CStarRing.norm_mem_unitary_mul _ (hU j), Matrix.l2_opNorm_diagonal]
  have hV := pairedTensor_unitary U hU
  have diag : pairedTensor A = pairedTensor U *
      pairedTensor (fun j => Matrix.diagonal (f j)) * star (pairedTensor U) := by
    rw [← pairedTensor_star, ← pairedTensor_mul, ← pairedTensor_mul]
    exact congrArg pairedTensor (funext spec)
  simp only [hnorm, diag, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
    CStarRing.norm_mem_unitary_mul _ hV, pairedTensor_diagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)).2
  intro x
  exact (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_pi_norm _ _))
