-- Prove2me | solution 1 for QIT.State.sandwichedRenyiBeigiNormalizedInputPath_scaled_contraction_of_re_eq_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:15.7676+00:00
-- url     : https://prove2.me/submissions/a029bae9-3a3a-4365-b134-fcecc63d868e

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_c3.hex_74.Thm_QIT_cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement























































































































open scoped Matrix.Norms.L2Operator

theorem solution
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    Matrix.conjTranspose (((C : ℂ)⁻¹) •
        sandwichedRenyiBeigiNormalizedInputPath A hA α C z) *
      (((C : ℂ)⁻¹) •
        sandwichedRenyiBeigiNormalizedInputPath A hA α C z) ≤ 1 := by
  let e : ℂ := (2 * (α : ℂ)) * z + (α : ℂ)
  let scalar : ℂ := Complex.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ))
  let c : ℂ := (C : ℂ)⁻¹ * scalar
  let P : CMatrix a := cMatrixPosDefComplexPower A hA e
  have he_re : e.re = 0 := by
    simp [e, hz]
    ring
  have hscalar_norm : ‖scalar‖ = C := by
    have hre :
        (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re =
          Real.log C := by
      simp [Complex.mul_re, he_re]
    calc
      ‖scalar‖ = Real.exp (((1 : ℂ) - e) * ((Real.log C : ℝ) : ℂ)).re := by
          simp [scalar, Complex.norm_exp]
      _ = Real.exp (Real.log C) := by rw [hre]
      _ = C := Real.exp_log hCpos
  have hc_norm : ‖c‖ = 1 := by
    calc
      ‖c‖ = ‖(C : ℂ)⁻¹‖ * ‖scalar‖ := by simp [c]
      _ = ‖(C : ℂ)‖⁻¹ * C := by rw [norm_inv, hscalar_norm]
      _ = C⁻¹ * C := by
            have hCnorm : ‖(C : ℂ)‖ = C := by
              rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hCpos)]
            rw [hCnorm]
      _ = 1 := by field_simp [ne_of_gt hCpos]
  have hc_star_mul : star c * c = 1 := by
    have hnormSq : Complex.normSq c = 1 := by
      rw [Complex.normSq_eq_norm_sq, hc_norm]
      norm_num
    change (starRingEnd ℂ) c * c = 1
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hnormSq
  have hc_mul_star : c * star c = 1 := by
    rw [mul_comm]
    exact hc_star_mul
  have hc_mul_star' : c * (starRingEnd ℂ) c = 1 := by
    simpa using hc_mul_star
  have hPunit : Matrix.conjTranspose P * P = (1 : CMatrix a) := by
    simpa [P, Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hA he_re
  have hpath :
      ((C : ℂ)⁻¹) • sandwichedRenyiBeigiNormalizedInputPath A hA α C z =
        c • P := by
    simp [sandwichedRenyiBeigiNormalizedInputPath, scalar, c, P, e, smul_smul,
      mul_assoc]
  rw [hpath]
  have heq :
      Matrix.conjTranspose (c • P) * (c • P) = (1 : CMatrix a) := by
    simp [Matrix.conjTranspose_smul, hPunit, smul_smul, hc_mul_star']
  rw [heq]
