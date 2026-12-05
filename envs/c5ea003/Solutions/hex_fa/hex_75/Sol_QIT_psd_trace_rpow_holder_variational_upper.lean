-- Prove2me | solution 1 for QIT.psd_trace_rpow_holder_variational_upper
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:49.402391+00:00
-- url     : https://prove2.me/submissions/7b9833eb-e4c3-4773-a06e-6cf807c3cd31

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
import Theorems.hex_66.hex_74.Thm_QIT_posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one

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
    {p q r : ℝ} (hpq : p.HolderConjugate q) (hr : r = 1 / q) :
    ((M * CFC.rpow N r).trace).re ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
  let B : CMatrix a := CFC.rpow N r
  have hB : B.PosSemidef := cMatrix_rpow_posSemidef (A := N) (s := r) hN
  have hr_nonneg : 0 ≤ r := by
    rw [hr]
    exact hpq.symm.one_div_nonneg
  have hq_nonneg : 0 ≤ q := le_of_lt hpq.symm.pos
  have hrq : r * q = 1 := by
    rw [hr]
    exact one_div_mul_cancel hpq.symm.ne_zero
  have hpow : CFC.rpow B q = N := by
    dsimp [B]
    change (N ^ r) ^ q = N
    rw [CFC.rpow_rpow_of_exponent_nonneg N r q hr_nonneg hq_nonneg
      (Matrix.nonneg_iff_posSemidef.mpr hN)]
    rw [hrq]
    simp [CFC.rpow_one N (ha := Matrix.nonneg_iff_posSemidef.mpr hN)]
  have hBq_eq : psdTracePower B hB q = 1 := by
    rw [psdTracePower, hpow, hNtr]
  have hBq : psdTracePower B hB q ≤ 1 := le_of_eq hBq_eq
  simpa [B] using
    posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
      (M := M) (B := B) hM hB hpq (le_of_lt hpq.symm.lt) hBq
