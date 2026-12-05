-- Prove2me | solution 1 for QIT.cMatrixPosDefComplexPower_affine_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:04.379248+00:00
-- url     : https://prove2.me/submissions/3ac0fbcd-c34a-4575-a30a-845e463f48a9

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
    {A : CMatrix a} (hA : A.PosDef) (m c : ℂ) :
    Differentiable ℂ fun z : ℂ => cMatrixPosDefComplexPower A hA (m * z + c) := by
  let U : Matrix.unitaryGroup a ℂ := hA.posSemidef.isHermitian.eigenvectorUnitary
  let D : ℂ → CMatrix a := fun z =>
    Matrix.diagonal
      (fun i =>
        Complex.exp
          ((m * z + c) *
            ((Real.log (hA.posSemidef.isHermitian.eigenvalues i) : ℝ) : ℂ)))
  have hD : Differentiable ℂ D := by
    apply differentiable_pi.2
    intro i
    apply differentiable_pi.2
    intro j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.diagonal]
      fun_prop
    · simp [D, Matrix.diagonal, hij]
  change Differentiable ℂ fun z : ℂ => (U : CMatrix a) * D z * star (U : CMatrix a)
  have hD_entry (r c' : a) : Differentiable ℂ fun z : ℂ => D z r c' := by
    exact differentiable_pi.mp (differentiable_pi.mp hD r) c'
  apply differentiable_pi.2
  intro i
  apply differentiable_pi.2
  intro j
  simp only [Matrix.mul_apply]
  have houter' : Differentiable ℂ
      (∑ x, fun z : ℂ => (∑ y, (U : CMatrix a) i y * D z y x) *
        star (U : CMatrix a) x j) :=
    Differentiable.sum (u := Finset.univ)
      (A := fun x z => (∑ y, (U : CMatrix a) i y * D z y x) *
        star (U : CMatrix a) x j)
      (fun x _ => by
        have hinner' : Differentiable ℂ
            (∑ y, fun z : ℂ => (U : CMatrix a) i y * D z y x) :=
          Differentiable.sum (u := Finset.univ)
            (A := fun y z => (U : CMatrix a) i y * D z y x)
            (fun y _ => (hD_entry y x).const_mul ((U : CMatrix a) i y))
        have hinner : Differentiable ℂ fun z : ℂ =>
            ∑ y, (U : CMatrix a) i y * D z y x := by
          convert hinner' using 1
          ext z
          simp
        exact hinner.mul_const (star (U : CMatrix a) x j))
  convert houter' using 1
  ext z
  simp
