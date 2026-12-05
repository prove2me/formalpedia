-- Prove2me | solution 1 for Nonadditivity.ShiftTests.shift_test_packing
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:21.869232+00:00
-- url     : https://prove2.me/submissions/ecd4bc28-b0bd-4eb6-b454-ec31be2b7415

import Definitions.hex_93.hex_07.Def_CapacityGap_ShiftTests
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Fourier readout in Proposition 9. -/

noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
namespace Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]











section Packing
open scoped MatrixOrder

private theorem kron_le_left {A B C : Matrix M M ℂ} (h : A ≤ B) (hc : 0 ≤ C) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  have hsub : (B-A) ⊗ₖ C = B ⊗ₖ C - A ⊗ₖ C := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [sub_mul]
  rw [Matrix.le_iff, ← hsub]
  exact (Matrix.le_iff.mp h).kronecker (Matrix.nonneg_iff_posSemidef.mp hc)

private theorem kron_le_right {A B C : Matrix M M ℂ} (h : A ≤ B) (hc : 0 ≤ C) :
    C ⊗ₖ A ≤ C ⊗ₖ B := by
  have hsub : C ⊗ₖ (B-A) = C ⊗ₖ B - C ⊗ₖ A := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [mul_sub]
  rw [Matrix.le_iff, ← hsub]
  exact (Matrix.nonneg_iff_posSemidef.mp hc).kronecker (Matrix.le_iff.mp h)

omit [Fintype M] [AddCommGroup X] in
private theorem kron_sum_left (A : X → Matrix M M ℂ) (B : Matrix M M ℂ) :
    (∑ x, A x) ⊗ₖ B = ∑ x, A x ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype M] [AddCommGroup X] in
private theorem kron_sum_right (A : Matrix M M ℂ) (B : X → Matrix M M ℂ) :
    A ⊗ₖ (∑ x, B x) = ∑ x, A ⊗ₖ B x := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [Fintype M] in
private theorem transpose_mono {A B : Matrix M M ℂ} (h : A ≤ B) : Aᵀ ≤ Bᵀ := by
  simpa only [Matrix.transpose_sub] using (Matrix.le_iff.mp h).transpose



end Packing

end Nonadditivity.ShiftTests

end

/-! The Fourier readout in Proposition 9. -/


open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
open Nonadditivity
open Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]












open scoped MatrixOrder

theorem solution [DecidableEq M] (E : X → Matrix M M ℂ) (H : ℝ) (hH : 0 < H)
    (h0 : ∀ x, 0 ≤ E x) (h1 : ∀ x, E x ≤ 1) (hpack : (∑ x, E x) ≤ H • 1) :
    (∀ s, 0 ≤ H⁻¹ • shiftTest E s ∧ H⁻¹ • shiftTest E s ≤ 1) ∧
    (∑ s, H⁻¹ • shiftTest E s) ≤ H • 1 := by
  classical
  have hconj (x : X) : (E x).map (starRingEnd ℂ) = (E x)ᵀ := by
    ext i j : 1
    exact (Matrix.nonneg_iff_posSemidef.mp (h0 x)).isHermitian.apply j i
  have ht (x : X) : (E x)ᵀ ≤ 1 := by simpa only [Matrix.transpose_one] using transpose_mono (h1 x)
  have hat (s : X) : (∑ x, E (x+s)) = ∑ x, E x := Equiv.sum_comp (Equiv.addRight s) E
  have hpos (s : X) : 0 ≤ shiftTest E s := by
    simp only [shiftTest, hconj]
    exact Finset.sum_nonneg fun x _ => ((Matrix.nonneg_iff_posSemidef.mp (h0 (x+s))).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (h0 x)).transpose).nonneg
  have hone (s : X) : shiftTest E s ≤ H • 1 := by
    calc
      _ = ∑ x, E (x+s) ⊗ₖ (E x)ᵀ := by simp only [shiftTest, hconj]
      _ ≤ ∑ x, E (x+s) ⊗ₖ (1 : Matrix M M ℂ) :=
        Finset.sum_le_sum (fun x _ => kron_le_right (ht x) (h0 (x+s)))
      _ = (∑ x, E x) ⊗ₖ (1 : Matrix M M ℂ) := by rw [← kron_sum_left, hat]
      _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ 1 := kron_le_left hpack Matrix.PosSemidef.one.nonneg
      _ = H • 1 := by rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  constructor
  · intro s
    exact ⟨smul_nonneg (inv_nonneg.mpr hH.le) (hpos s), by
      simpa [smul_smul, hH.ne'] using smul_le_smul_of_nonneg_left (hone s) (inv_nonneg.mpr hH.le)⟩
  · have htsum : (∑ x, (E x)ᵀ) ≤ H • 1 := by
      simpa only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_one] using transpose_mono hpack
    have htspos : 0 ≤ ∑ x, (E x)ᵀ := Finset.sum_nonneg fun x _ => (Matrix.nonneg_iff_posSemidef.mp (h0 x)).transpose.nonneg
    have hsum : (∑ s, shiftTest E s) = (∑ x, E x) ⊗ₖ (∑ x, (E x)ᵀ) := by
      simp only [shiftTest, hconj]
      rw [Finset.sum_comm, kron_sum_right]
      apply Finset.sum_congr rfl
      intro x _
      rw [← kron_sum_left]
      exact congrArg (· ⊗ₖ (E x)ᵀ) (Equiv.sum_comp (Equiv.addLeft x) E)
    have both : (∑ s, shiftTest E s) ≤ H • (H • (1 : Matrix (M × M) (M × M) ℂ)) := by
      rw [hsum]
      calc
        _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ (∑ x, (E x)ᵀ) := kron_le_left hpack htspos
        _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ (H • (1 : Matrix M M ℂ)) :=
          kron_le_right htsum (smul_nonneg hH.le Matrix.PosSemidef.one.nonneg)
        _ = _ := by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rw [← Finset.smul_sum]
    simpa only [smul_smul, inv_mul_cancel_left₀ hH.ne'] using
      smul_le_smul_of_nonneg_left both (inv_nonneg.mpr hH.le)
