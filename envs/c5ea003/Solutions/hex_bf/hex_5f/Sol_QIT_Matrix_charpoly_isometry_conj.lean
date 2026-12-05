-- Prove2me | solution 1 for QIT.Matrix.charpoly_isometry_conj
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:25.038628+00:00
-- url     : https://prove2.me/submissions/b354457f-964d-478c-91b3-4f4ceda0074f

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























open QIT
open QIT.Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]

theorem solution
    (V : Matrix r a ℂ) (A : CMatrix a)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a)) :
    Polynomial.X ^ Fintype.card a *
        (V * A * Matrix.conjTranspose V).charpoly =
      Polynomial.X ^ Fintype.card r * A.charpoly := by
  have h :=
    Matrix.charpoly_mul_comm' (A := V * A) (B := Matrix.conjTranspose V)
  have hleft : (V * A) * Matrix.conjTranspose V =
      V * A * Matrix.conjTranspose V := by
    simp [Matrix.mul_assoc]
  have hright : Matrix.conjTranspose V * (V * A) = A := by
    calc
      Matrix.conjTranspose V * (V * A) =
          (Matrix.conjTranspose V * V) * A := by
            rw [Matrix.mul_assoc]
      _ = (1 : CMatrix a) * A := by rw [hV]
      _ = A := by simp
  rw [hleft, hright] at h
  exact h
