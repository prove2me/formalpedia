-- Prove2me | solution 1 for QIT.psd_trace_rpow_reverse_holder_variational
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:49:50.625224+00:00
-- url     : https://prove2.me/submissions/aaa4e447-2c32-492d-b92e-11ba411d050c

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
import Theorems.hex_af.hex_57.Thm_QIT_cMatrix_rpow_unitary_conj
import Theorems.hex_8c.hex_6b.Thm_QIT_psdTracePower_le_posSemidef_sum_diagonal_re_rpow
import Theorems.hex_fb.hex_69.Thm_QIT_real_sum_rpow_one_div_le_reverse_holder
import Theorems.hex_a1.hex_f6.Thm_QIT_trace_mul_cMatrix_rpow_eq_conjugate_diag_sum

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





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity









/-- PSD power traces are invariant under unitary conjugation. -/
theorem psdTracePower_unitary_conj
    (U : Matrix.unitaryGroup a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) :
    psdTracePower (star (U : CMatrix a) * A * (U : CMatrix a))
      (posSemidef_unitary_conj hA U) p =
      psdTracePower A hA p := by
  rw [psdTracePower, psdTracePower, cMatrix_rpow_unitary_conj hA U hp]
  rw [Matrix.trace_mul_cycle]
  simp






























































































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
    {M N : CMatrix a} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hNtr : N.trace.re = 1)
    (hSupport : Matrix.Supports M N)
    {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : r = 1 - 1 / p) :
    psdSchattenPNorm M hM ⟨p, hp0⟩ ≤ ((M * CFC.rpow N r).trace).re := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let M' : CMatrix a := star (U : CMatrix a) * M * (U : CMatrix a)
  let x : a → ℝ := fun i => (M' i i).re
  let w : a → ℝ := fun i => hN.isHermitian.eigenvalues i
  have hM' : M'.PosSemidef := by
    simpa [M'] using posSemidef_unitary_conj hM U
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    exact posSemidef_diagonal_re_nonneg hM' i
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    exact hN.eigenvalues_nonneg i
  have hwsum : ∑ i, w i = 1 := by
    have htrace := congrArg Complex.re hN.isHermitian.trace_eq_sum_eigenvalues
    simpa [w, hNtr] using htrace.symm
  have hsupp : ∀ i, w i = 0 → x i = 0 := by
    intro i hi
    simpa [x, w, M', U] using
      supports_conjugate_diagonal_re_eq_zero (M := M) (N := N) hN hSupport
        (i := i) hi
  have hscalar :
      (∑ i, x i ^ p) ^ (1 / p) ≤
        ∑ i, x i * w i ^ (1 - 1 / p) :=
    real_sum_rpow_one_div_le_reverse_holder hp0 hp1 hx hw hwsum hsupp
  have htrace :
      ((M * CFC.rpow N r).trace).re =
        ∑ i, x i * w i ^ r := by
    simpa [x, w, M', U] using
      trace_mul_cMatrix_rpow_eq_conjugate_diag_sum (N := N) M hN r
  have hscalar_r :
      (∑ i, x i ^ p) ^ (1 / p) ≤
        ∑ i, x i * w i ^ r := by
    simpa [hr, x, w] using hscalar
  have htracePower_conj :
      psdTracePower M' hM' p = psdTracePower M hM p := by
    simpa [M'] using psdTracePower_unitary_conj U hM (p := p) (le_of_lt hp0)
  have hdiag_bound : psdTracePower M' hM' p ≤ ∑ i, x i ^ p := by
    simpa [x] using
      psdTracePower_le_posSemidef_sum_diagonal_re_rpow hM'
        (p := p) (le_of_lt hp0) (le_of_lt hp1)
  have hnorm_bound :
      psdSchattenPNorm M hM ⟨p, hp0⟩ ≤ (∑ i, x i ^ p) ^ (1 / p) := by
    rw [psdSchattenPNorm, Internal.psdSchattenExpression]
    rw [← htracePower_conj]
    exact Real.rpow_le_rpow
      (psdTracePower_nonneg M' hM' p) hdiag_bound (one_div_nonneg.mpr (le_of_lt hp0))
  calc
    psdSchattenPNorm M hM ⟨p, hp0⟩ ≤ (∑ i, x i ^ p) ^ (1 / p) := hnorm_bound
    _ ≤ ∑ i, x i * w i ^ r := hscalar_r
    _ = ((M * CFC.rpow N r).trace).re := htrace.symm
