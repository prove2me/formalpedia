-- Prove2me | solution 1 for QIT.psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:50:46.050458+00:00
-- url     : https://prove2.me/submissions/d91c23b0-c4d0-421b-bfc1-800e784af8d7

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
import Theorems.hex_b4.hex_88.Thm_QIT_trace_mul_unitary_conj_diagonal_ofReal_re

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





















/-- Power-of-power reduction for PSD matrices and nonnegative exponents. -/
theorem cMatrix_rpow_rpow_of_nonneg {A : CMatrix a} (hA : A.PosSemidef)
    {r t s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t = s) :
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A s := by
  rw [show CFC.rpow (CFC.rpow A r) t = CFC.rpow A (r * t) by
    exact CFC.rpow_rpow_of_exponent_nonneg A r t hr ht
      (Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hrt]























/-- Real powers of a PSD matrix are diagonalized by the same eigenbasis, with
entrywise real powers of the eigenvalues. -/
theorem cMatrix_rpow_eq_eigenbasis_diagonal
    {A : CMatrix a} (hA : A.PosSemidef) (s : ℝ) :
    CFC.rpow A s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a) := by
  change A ^ s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a)
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def]


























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
    {B : CMatrix a} (hB : B.PosSemidef) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hbound : ∀ M : CMatrix a, ∀ hM : M.PosSemidef,
      ((M * B).trace).re ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩) :
    psdTracePower B hB q ≤ 1 := by
  classical
  let S : ℝ := psdTracePower B hB q
  let M : CMatrix a := CFC.rpow B (q - 1)
  have hM : M.PosSemidef := by
    simpa [M] using cMatrix_rpow_posSemidef (A := B) (s := q - 1) hB
  have hp_pos : 0 < p := hpq.pos
  have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_sub_pos : 0 < q - 1 := hpq.symm.sub_one_pos
  have hq_sub_nonneg : 0 ≤ q - 1 := le_of_lt hq_sub_pos
  have hS_nonneg : 0 ≤ S := by
    simpa [S] using psdTracePower_nonneg B hB q
  have htrace_eq : ((M * B).trace).re = S := by
    let U : Matrix.unitaryGroup a ℂ := hB.isHermitian.eigenvectorUnitary
    let d : a → ℝ := fun i => hB.isHermitian.eigenvalues i
    have hMdiag :
        M =
          (U : CMatrix a) *
            Matrix.diagonal (fun i => ((d i ^ (q - 1) : ℝ) : ℂ)) *
              star (U : CMatrix a) := by
      simpa [M, U, d] using cMatrix_rpow_eq_eigenbasis_diagonal hB (q - 1)
    have hBdiag :
        B =
          (U : CMatrix a) *
            Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) *
              star (U : CMatrix a) := by
      simpa [U, d, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
        using hB.isHermitian.spectral_theorem
    have hterm : ∀ i, d i ^ (q - 1) * d i = d i ^ q := by
      intro i
      have hd_nonneg : 0 ≤ d i := hB.eigenvalues_nonneg i
      by_cases hzero : d i = 0
      · simp [hzero, Real.zero_rpow (ne_of_gt hq_sub_pos),
          Real.zero_rpow (ne_of_gt hq_pos)]
      · have hd_pos : 0 < d i := lt_of_le_of_ne hd_nonneg (Ne.symm hzero)
        calc
          d i ^ (q - 1) * d i =
              d i ^ (q - 1) * d i ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = d i ^ ((q - 1) + 1) := by
                rw [← Real.rpow_add hd_pos]
          _ = d i ^ q := by ring_nf
    calc
      ((M * B).trace).re =
          ((((U : CMatrix a) *
                Matrix.diagonal (fun i => ((d i ^ (q - 1) : ℝ) : ℂ)) *
                  star (U : CMatrix a)) *
              ((U : CMatrix a) *
                Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) *
                  star (U : CMatrix a))).trace).re := by
            rw [hMdiag, hBdiag]
      _ = ∑ i, d i ^ (q - 1) * d i := by
            simpa using
              trace_mul_unitary_conj_diagonal_ofReal_re
                U (fun i => d i ^ (q - 1)) d
      _ = ∑ i, d i ^ q := by
            exact Finset.sum_congr rfl fun i _ => hterm i
      _ = S := by
            simpa [S, d] using (psdTracePower_eq_sum_eigenvalues_rpow B hB q).symm
  have hM_power : psdTracePower M hM p = S := by
    have hmul : (q - 1) * p = q := hpq.symm.sub_one_mul_conj
    have hpow : CFC.rpow M p = CFC.rpow B q := by
      simpa [M] using
        cMatrix_rpow_rpow_of_nonneg hB hq_sub_nonneg hp_nonneg hmul
    calc
      psdTracePower M hM p = (CFC.rpow M p).trace.re := rfl
      _ = (CFC.rpow B q).trace.re := by rw [hpow]
      _ = S := rfl
  have hS_le_norm : S ≤ psdSchattenPNorm M hM ⟨p, hp_pos⟩ := by
    simpa [htrace_eq] using hbound M hM
  have hM_trace_re : (CFC.rpow M p).trace.re = S := by
    change psdTracePower M hM p = S
    exact hM_power
  have hM_pow_trace_re : (trace (M ^ p)).re = S := by
    simpa using hM_trace_re
  have hS_le_rpow : S ≤ S ^ p⁻¹ := by
    simpa [psdSchattenPNorm, Internal.psdSchattenExpression,
      hM_pow_trace_re, one_div] using hS_le_norm
  by_contra hnot
  have hS_gt_one : 1 < S := lt_of_not_ge hnot
  have hS_pow_le : S ^ p ≤ S := by
    have hle := (Real.le_rpow_inv_iff_of_pos hS_nonneg hS_nonneg hp_pos).mp
      hS_le_rpow
    simpa using hle
  have hS_lt_pow : S < S ^ p :=
    Real.self_lt_rpow_of_one_lt hS_gt_one hpq.lt
  linarith
