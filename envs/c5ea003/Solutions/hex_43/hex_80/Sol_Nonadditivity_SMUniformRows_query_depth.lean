-- Prove2me | solution 1 for Nonadditivity.SMUniformRows.query_depth
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:58.754534+00:00
-- url     : https://prove2.me/submissions/cbf4d0a4-09a7-43d5-b235-81310b5583f8

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_c6.hex_d7.Def_CapacityGap_SMUniformRowsSampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Number of independent queries for a uniform word set, including the
case in which its size is below the list-recovery threshold. -/

open Nonadditivity
open Nonadditivity.SMUniformRows

theorem solution {p B M b : ℕ} (hp : 1 < p) (hB : 0 < B) (hM : 0 < M)
    (hwords : M ≤ p ^ b) :
    ∃ ℓ ≤ b, Real.log M - Real.log (B:ℝ) - Real.log p ≤ ℓ * Real.log p ∧
      ∀ j < ℓ, p^j * B * p ≤ M := by
  let ℓ := Nat.log p (M/B)
  have above : M < p^(ℓ+1)*B :=
    (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_pow_succ_log_self hp _)
  have below (h : 0 < ℓ) : p^ℓ*B ≤ M := by
    apply (Nat.le_div_iff_mul_le hB).mp
    apply Nat.pow_log_le_self
    intro hz
    simp [ℓ, hz] at h
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · by_cases h : 0 < ℓ
    · apply (Nat.pow_le_pow_iff_right hp).mp
      exact (Nat.le_mul_of_pos_right _ hB).trans ((below h).trans hwords)
    · omega
  · have logBound := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hM)
      (show (M : ℝ) ≤ (p:ℝ)^(ℓ+1)*B by exact_mod_cast above.le)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_succ] at logBound
    linarith only [logBound]
  · intro j hj
    have h := Nat.pow_le_pow_right (by omega : 0 < p) (show j+1 ≤ ℓ by omega)
    calc p^j*B*p = p^(j+1)*B := by rw [pow_succ]; ring
         _ ≤ p^ℓ*B := Nat.mul_le_mul_right B h
         _ ≤ M := below (by omega)
