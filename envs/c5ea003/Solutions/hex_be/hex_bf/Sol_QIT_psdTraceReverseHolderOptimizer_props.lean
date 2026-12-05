-- Prove2me | solution 1 for QIT.psdTraceReverseHolderOptimizer_props
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:51:08.390129+00:00
-- url     : https://prove2.me/submissions/693d4c71-6873-461a-a818-25100cfe0fe1

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic
import Theorems.hex_bd.hex_6d.Thm_QIT_cMatrix_rpow_unitary_conj_diagonal_ofReal
import Theorems.hex_ea.hex_30.Thm_QIT_real_sum_reverse_holder_optimizer_value
import Theorems.hex_b4.hex_88.Thm_QIT_trace_mul_unitary_conj_diagonal_ofReal_re
import Theorems.hex_5a.hex_d0.Thm_QIT_trace_unitary_conj_diagonal_ofReal_re

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]























namespace Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end Matrix








































































namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State















/-- PSD power traces unfold to the sum of eigenvalue powers. -/
theorem psdTracePower_eq_sum_eigenvalues_rpow
    (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    psdTracePower A hA p = ∑ i, hA.isHermitian.eigenvalues i ^ p := by
  rw [psdTracePower]
  change (Matrix.trace (A ^ p)).re = ∑ i, hA.isHermitian.eigenvalues i ^ p
  rw [CFC.rpow_eq_cfc_real (a := A) (y := p)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_apply]





section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace SchattenOrder



















end SchattenOrder











































































































































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

open QIT

universe u v



variable {a : Type u} [Fintype a] [DecidableEq a]























namespace QIT.Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end QIT.Matrix








































































namespace QIT.State

variable {b : Type v} [Fintype b] [DecidableEq b]





end QIT.State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace QIT.SchattenOrder



















end QIT.SchattenOrder

theorem solution
    {M : CMatrix a} (hM : M.PosSemidef)
    {p : ℝ} (hp0 : 0 < p)
    (hSpos : 0 < psdTracePower M hM p) :
    ∃ _hN : (psdTraceReverseHolderOptimizer M hM p).PosSemidef,
      (psdTraceReverseHolderOptimizer M hM p).trace.re = 1 ∧
        Matrix.Supports M (psdTraceReverseHolderOptimizer M hM p) ∧
          psdSchattenPNorm M hM ⟨p, hp0⟩ =
            ((M * CFC.rpow (psdTraceReverseHolderOptimizer M hM p)
                (1 - 1 / p)).trace).re := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
  let d : a → ℝ := fun i => hM.isHermitian.eigenvalues i
  let S : ℝ := psdTracePower M hM p
  let n : a → ℝ := fun i => d i ^ p / S
  let N : CMatrix a := (U : CMatrix a) *
    Matrix.diagonal (fun i => ((n i : ℝ) : ℂ)) * star (U : CMatrix a)
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    exact hM.eigenvalues_nonneg i
  have hSsum : S = ∑ i, d i ^ p := by
    simpa [S, d] using psdTracePower_eq_sum_eigenvalues_rpow M hM p
  have hSposS : 0 < S := by
    simpa [S] using hSpos
  have hSpos_sum : 0 < ∑ i, d i ^ p := by
    simpa [hSsum] using hSposS
  have hn_nonneg : ∀ i, 0 ≤ n i := by
    intro i
    exact div_nonneg (Real.rpow_nonneg (hd i) p) (le_of_lt hSpos)
  have hN : N.PosSemidef := by
    have hdiag : (Matrix.diagonal fun i => ((n i : ℝ) : ℂ) : CMatrix a).PosSemidef :=
      Matrix.PosSemidef.diagonal (d := fun i => ((n i : ℝ) : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ ((n i : ℝ) : ℂ)
        exact_mod_cast hn_nonneg i)
    simpa [N] using hdiag.mul_mul_conjTranspose_same (U : CMatrix a)
  have hNtr : N.trace.re = 1 := by
    calc
      N.trace.re = ∑ i, n i := by
        simpa [N] using trace_unitary_conj_diagonal_ofReal_re U n
      _ = (∑ i, d i ^ p) / S := by
        simp [n, Finset.sum_div]
      _ = 1 := by
        rw [← hSsum]
        exact div_self (ne_of_gt hSpos)
  have hMdiag :
      M = (U : CMatrix a) * (Matrix.diagonal fun i => ((d i : ℝ) : ℂ)) *
        star (U : CMatrix a) := by
    simpa [U, d, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hM.isHermitian.spectral_theorem
  have hSupport : Matrix.Supports M N := by
    have hdiagSupport :
        Matrix.Supports
          (Matrix.diagonal fun i => ((d i : ℝ) : ℂ) : CMatrix a)
          (Matrix.diagonal fun i => ((n i : ℝ) : ℂ) : CMatrix a) := by
      apply Matrix.Supports.diagonal_of_real_zero_imp_zero
      intro i hi
      have hnum : d i ^ p = 0 := by
        have hS_ne : S ≠ 0 := ne_of_gt hSpos
        exact (div_eq_zero_iff.mp hi).resolve_right hS_ne
      exact (Real.rpow_eq_zero (hd i) (ne_of_gt hp0)).mp hnum
    have hconj := Matrix.Supports.unitary_conj hdiagSupport U
    simpa [N, hMdiag] using hconj
  let r : ℝ := 1 - 1 / p
  have hNpow :
      CFC.rpow N r =
        (U : CMatrix a) *
          Matrix.diagonal (fun i => ((n i ^ r : ℝ) : ℂ)) *
          star (U : CMatrix a) := by
    simpa [N] using cMatrix_rpow_unitary_conj_diagonal_ofReal U n hn_nonneg r
  have htrace :
      ((M * CFC.rpow N r).trace).re = ∑ i, d i * n i ^ r := by
    rw [hMdiag, hNpow]
    simpa using trace_mul_unitary_conj_diagonal_ofReal_re U d (fun i => n i ^ r)
  have hscalar :
      ∑ i, d i * n i ^ r = (∑ i, d i ^ p) ^ (1 / p) := by
    have hn_eq : ∀ i, n i = d i ^ p / (∑ j, d j ^ p) := by
      intro i
      simp [n, hSsum]
    calc
      ∑ i, d i * n i ^ r =
          ∑ i, d i * (d i ^ p / (∑ j, d j ^ p)) ^ r := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hn_eq i]
      _ = (∑ i, d i ^ p) ^ (1 / p) := by
            simpa [r] using
              real_sum_reverse_holder_optimizer_value (ι := a) (x := d) hp0 hd hSpos_sum
  have hnorm :
      psdSchattenPNorm M hM ⟨p, hp0⟩ = (∑ i, d i ^ p) ^ (1 / p) := by
    rw [psdSchattenPNorm, Internal.psdSchattenExpression,
      psdTracePower_eq_sum_eigenvalues_rpow]
    simp [d]
  have hattain :
      psdSchattenPNorm M hM ⟨p, hp0⟩ =
        ((M * CFC.rpow N (1 - 1 / p)).trace).re := by
    calc
      psdSchattenPNorm M hM ⟨p, hp0⟩ = (∑ i, d i ^ p) ^ (1 / p) := hnorm
      _ = ∑ i, d i * n i ^ r := hscalar.symm
      _ = ((M * CFC.rpow N (1 - 1 / p)).trace).re := by
        simpa [r] using htrace.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [psdTraceReverseHolderOptimizer, U, d, S, n, N] using hN
  · simpa [psdTraceReverseHolderOptimizer, U, d, S, n, N] using hNtr
  · simpa [psdTraceReverseHolderOptimizer, U, d, S, n, N] using hSupport
  · simpa [psdTraceReverseHolderOptimizer, U, d, S, n, N] using hattain
