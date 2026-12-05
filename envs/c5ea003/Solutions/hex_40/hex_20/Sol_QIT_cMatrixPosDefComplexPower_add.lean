-- Prove2me | solution 1 for QIT.cMatrixPosDefComplexPower_add
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:50.925398+00:00
-- url     : https://prove2.me/submissions/f896c8cb-c57f-417b-8219-570c22a02df5

import Definitions.hex_c9.hex_3d.Def_QIT_States_Schatten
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

theorem solution
    {A : CMatrix a} (hA : A.PosDef) (z w : ℂ) :
    cMatrixPosDefComplexPower A hA z *
        cMatrixPosDefComplexPower A hA w =
      cMatrixPosDefComplexPower A hA (z + w) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let d : a → ℝ := hA.posSemidef.isHermitian.eigenvalues
  let Z : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)))
  let W : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp (w * ((Real.log (d i) : ℝ) : ℂ)))
  let ZW : CMatrix a :=
    Matrix.diagonal
      (fun i => Complex.exp ((z + w) * ((Real.log (d i) : ℝ) : ℂ)))
  have hdiag : Z * W = ZW := by
    ext i j
    by_cases hij : i = j
    · subst j
      have harg :
          z * ((Real.log (d i) : ℝ) : ℂ) +
              w * ((Real.log (d i) : ℝ) : ℂ) =
            (z + w) * ((Real.log (d i) : ℝ) : ℂ) := by ring
      have hmul :
          Complex.exp (z * ((Real.log (d i) : ℝ) : ℂ)) *
              Complex.exp (w * ((Real.log (d i) : ℝ) : ℂ)) =
            Complex.exp ((z + w) * ((Real.log (d i) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, harg]
      simpa [Z, W, ZW, Matrix.mul_apply, Matrix.diagonal] using hmul
    · simp [Z, W, ZW, Matrix.mul_apply, Matrix.diagonal, hij]
  have hUstarU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
    Unitary.coe_star_mul_self U
  change ((U : CMatrix a) * Z * star (U : CMatrix a)) *
      ((U : CMatrix a) * W * star (U : CMatrix a)) =
    (U : CMatrix a) * ZW * star (U : CMatrix a)
  calc
    ((U : CMatrix a) * Z * star (U : CMatrix a)) *
        ((U : CMatrix a) * W * star (U : CMatrix a)) =
        (U : CMatrix a) * (Z * W) * star (U : CMatrix a) := by
          calc
            ((U : CMatrix a) * Z * star (U : CMatrix a)) *
                ((U : CMatrix a) * W * star (U : CMatrix a)) =
                (U : CMatrix a) * Z * (star (U : CMatrix a) *
                  (U : CMatrix a)) * W * star (U : CMatrix a) := by
                    noncomm_ring
            _ = (U : CMatrix a) * Z * 1 * W * star (U : CMatrix a) := by
                  rw [hUstarU]
            _ = (U : CMatrix a) * (Z * W) * star (U : CMatrix a) := by
                  simp [Matrix.mul_assoc]
    _ = (U : CMatrix a) * ZW * star (U : CMatrix a) := by rw [hdiag]
