-- Prove2me | solution 1 for QIT.posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:18.03915+00:00
-- url     : https://prove2.me/submissions/c5ab2369-0cbc-47af-b1af-b0809d5f2b7c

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
    {M B : CMatrix a} (hM : M.PosSemidef) :
    ((M * B).trace).re =
      ∑ i, hM.isHermitian.eigenvalues i *
        ((star (hM.isHermitian.eigenvectorUnitary : CMatrix a) * B *
          (hM.isHermitian.eigenvectorUnitary : CMatrix a)) i i).re := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal
    (fun i => ((hM.isHermitian.eigenvalues i : ℝ) : ℂ))
  let B' : CMatrix a := star (U : CMatrix a) * B * (U : CMatrix a)
  have hMdiag : M = (U : CMatrix a) * D * (U⁻¹ : Matrix.unitaryGroup a ℂ) := by
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hM.isHermitian.spectral_theorem
  have htrace :
      (M * B).trace = (D * B').trace := by
    calc
      (M * B).trace =
          (((U : CMatrix a) * D * (U⁻¹ : Matrix.unitaryGroup a ℂ)) * B).trace := by
            rw [hMdiag]
      _ = (((U : CMatrix a) * (D * (star (U : CMatrix a) * B)))).trace := by
            rw [Matrix.mul_assoc]
            simp [Matrix.mul_assoc]
      _ = ((D * (star (U : CMatrix a) * B)) * (U : CMatrix a)).trace := by
            exact Matrix.trace_mul_comm (U : CMatrix a)
              (D * (star (U : CMatrix a) * B))
      _ = (D * B').trace := by
            simp [B', Matrix.mul_assoc]
  have hdiag :
      (D * B').trace =
        ∑ i, ((hM.isHermitian.eigenvalues i : ℝ) : ℂ) * B' i i := by
    simp [D, Matrix.trace, Matrix.diagonal_mul]
  have hre := congrArg Complex.re (htrace.trans hdiag)
  simpa [U, B', Complex.mul_re] using hre
