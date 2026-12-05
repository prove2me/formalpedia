-- Prove2me | solution 1 for QIT.State.cMatrixPosDefComplexPower_l2OperatorNorm_eq_re
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:08.276504+00:00
-- url     : https://prove2.me/submissions/22870326-b783-4b80-8b37-69d6750f9d49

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
import Theorems.hex_75.hex_8c.Thm_QIT_cMatrixPosDefComplexPower_star_mul_self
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





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint







open scoped Matrix.Norms.L2Operator

theorem solution
    {A : CMatrix a} (hA : A.PosDef) (z : ℂ) :
    ‖cMatrixPosDefComplexPower A hA z‖ =
      ‖cMatrixPosDefComplexPower A hA ((z.re : ℝ) : ℂ)‖ := by
  let Pz : CMatrix a := cMatrixPosDefComplexPower A hA z
  let Pr : CMatrix a := cMatrixPosDefComplexPower A hA ((z.re : ℝ) : ℂ)
  have hzstar : Matrix.conjTranspose Pz * Pz = CFC.rpow A (2 * z.re) := by
    simpa [Pz, Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self hA z
  have hr_re : (((z.re : ℝ) : ℂ)).re = z.re := by simp
  have hrstar : Matrix.conjTranspose Pr * Pr = CFC.rpow A (2 * z.re) := by
    simpa [Pr, hr_re, Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self hA (((z.re : ℝ) : ℂ))
  have hzsq : ‖Pz‖ * ‖Pz‖ = ‖CFC.rpow A (2 * z.re)‖ := by
    calc
      ‖Pz‖ * ‖Pz‖ = ‖Matrix.conjTranspose Pz * Pz‖ := by
        simpa [Matrix.star_eq_conjTranspose] using
          (CStarRing.norm_star_mul_self (x := Pz)).symm
      _ = ‖CFC.rpow A (2 * z.re)‖ := by rw [hzstar]
  have hrsq : ‖Pr‖ * ‖Pr‖ = ‖CFC.rpow A (2 * z.re)‖ := by
    calc
      ‖Pr‖ * ‖Pr‖ = ‖Matrix.conjTranspose Pr * Pr‖ := by
        simpa [Matrix.star_eq_conjTranspose] using
          (CStarRing.norm_star_mul_self (x := Pr)).symm
      _ = ‖CFC.rpow A (2 * z.re)‖ := by rw [hrstar]
  have hsq : ‖Pz‖ ^ 2 = ‖Pr‖ ^ 2 := by
    rw [pow_two, pow_two, hzsq, hrsq]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim id (fun hneg => by
    have hpz := norm_nonneg Pz
    have hpr := norm_nonneg Pr
    nlinarith)
