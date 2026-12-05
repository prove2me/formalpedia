-- Prove2me | solution 1 for QIT.psdTracePower_isometry_conj
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:46.702749+00:00
-- url     : https://prove2.me/submissions/bb678c60-e43a-4afc-a788-0d17c432aa2c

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
import Theorems.hex_bf.hex_5f.Thm_QIT_Matrix_charpoly_isometry_conj
import Theorems.hex_c4.hex_13.Thm_QIT_Matrix_roots_re_rpow_sum_eq_of_X_pow_mul_eq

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

theorem solution
    {r : Type v} [Fintype r] [DecidableEq r]
    (V : Matrix r a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a))
    {p : ℝ} (hp : 0 < p) :
    psdTracePower (V * A * Matrix.conjTranspose V)
        (hA.mul_mul_conjTranspose_same V) p =
      psdTracePower A hA p := by
  rw [psdTracePower_eq_sum_eigenvalues_rpow,
    psdTracePower_eq_sum_eigenvalues_rpow]
  have hpoly := Matrix.charpoly_isometry_conj (V := V) A hV
  have hP : (V * A * Matrix.conjTranspose V).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hQ : A.charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hroot :=
    Matrix.roots_re_rpow_sum_eq_of_X_pow_mul_eq (p := p) hp hP hQ hpoly
  have hVA := hA.mul_mul_conjTranspose_same V
  have hrootsVA := hVA.isHermitian.roots_charpoly_eq_eigenvalues
  have hrootsA := hA.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hrootsVA, hrootsA] at hroot
  simpa using hroot
