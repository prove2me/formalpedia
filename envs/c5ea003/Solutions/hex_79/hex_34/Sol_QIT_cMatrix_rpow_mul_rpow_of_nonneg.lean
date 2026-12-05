-- Prove2me | solution 1 for QIT.cMatrix_rpow_mul_rpow_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:59.78309+00:00
-- url     : https://prove2.me/submissions/116f37ff-99c3-475a-8dd4-dcc124b87b23

import Definitions.hex_51.hex_83.Def_QIT_Information_Renyi_FrankLieb_Variational
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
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
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

theorem solution
    {A : CMatrix a} (hA : A.PosSemidef) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    CFC.rpow A r * CFC.rpow A s = CFC.rpow A (r + s) := by
  let rNN : ℝ≥0 := ⟨r, hr⟩
  let sNN : ℝ≥0 := ⟨s, hs⟩
  by_cases hr_zero : rNN = 0
  · have hr' : r = 0 := by
      have hcoe := congrArg (fun x : ℝ≥0 => x.val) hr_zero
      simpa [rNN] using hcoe
    have hzero : CFC.rpow A (0 : ℝ) = 1 := by
      simp only [CFC.rpow]
      simpa using cfc_const_one (R := ℝ≥0) A
    rw [hr', zero_add, hzero, Matrix.one_mul]
  · by_cases hs_zero : sNN = 0
    · have hs' : s = 0 := by
        have hcoe := congrArg (fun x : ℝ≥0 => x.val) hs_zero
        simpa [sNN] using hcoe
      have hzero : CFC.rpow A (0 : ℝ) = 1 := by
        simp only [CFC.rpow]
        simpa using cfc_const_one (R := ℝ≥0) A
      rw [hs', add_zero, hzero, Matrix.mul_one]
    · have hsum : ((rNN + sNN : ℝ≥0) : ℝ) = r + s := by rfl
      have hrNN_pos : 0 < rNN := pos_iff_ne_zero.mpr hr_zero
      have hsNN_pos : 0 < sNN := pos_iff_ne_zero.mpr hs_zero
      have hadd : A ^ (rNN + sNN) = A ^ rNN * A ^ sNN :=
        CFC.nnrpow_add (a := A) hrNN_pos hsNN_pos
      have hrpow : A ^ rNN = CFC.rpow A r := by
        simpa [rNN] using (CFC.nnrpow_eq_rpow (a := A) hrNN_pos)
      have hspow : A ^ sNN = CFC.rpow A s := by
        simpa [sNN] using (CFC.nnrpow_eq_rpow (a := A) hsNN_pos)
      have hsumpow : A ^ (rNN + sNN) = CFC.rpow A (r + s) := by
        simpa [rNN, sNN, hsum] using (CFC.nnrpow_eq_rpow (a := A)
          (add_pos hrNN_pos hsNN_pos))
      rw [← hrpow, ← hspow, ← hsumpow, hadd]
