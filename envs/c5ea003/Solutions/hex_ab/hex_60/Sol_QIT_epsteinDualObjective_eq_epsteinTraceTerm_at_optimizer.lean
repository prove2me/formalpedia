-- Prove2me | solution 1 for QIT.epsteinDualObjective_eq_epsteinTraceTerm_at_optimizer
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:41:51.615538+00:00
-- url     : https://prove2.me/submissions/a8ba6310-617f-4203-9db4-a7187143ddb9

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
import Theorems.hex_79.hex_34.Thm_QIT_cMatrix_rpow_mul_rpow_of_nonneg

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





















/-- Power-of-power reduction for PSD matrices and nonnegative exponents. -/
theorem cMatrix_rpow_rpow_of_nonneg {A : CMatrix a} (hA : A.PosSemidef)
    {r t s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t = s) :
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A s := by
  rw [show CFC.rpow (CFC.rpow A r) t = CFC.rpow A (r * t) by
    exact CFC.rpow_rpow_of_exponent_nonneg A r t hr ht
      (Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hrt]


















































namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State





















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
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]




















































/-- The inner Epstein matrix `K† σ^c K` is PSD for PSD `σ`. -/
theorem epsteinTraceTerm_inner_posSemidef
    (K : CMatrix a) {σ : CMatrix a} (hσ : σ.PosSemidef) (c : ℝ) :
    (star K * CFC.rpow σ c * K).PosSemidef := by
  have hσc : (CFC.rpow σ c).PosSemidef :=
    cMatrix_rpow_posSemidef (A := σ) (s := c) hσ
  exact Matrix.PosSemidef.conjTranspose_mul_mul_same hσc K



























end

end QIT

end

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
    (K : CMatrix a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    {c : ℝ} (hc_pos : 0 < c) (hc_lt_one : c < 1) :
    epsteinDualObjective K σ
      (CFC.rpow (star K * CFC.rpow σ c * K) (1 / c)) c =
        epsteinTraceTerm K σ c := by
  let M : CMatrix a := star K * CFC.rpow σ c * K
  have hM : M.PosSemidef := by
    simpa [M] using epsteinTraceTerm_inner_posSemidef K hσ c
  have hinv_nonneg : 0 ≤ (1 / c : ℝ) := div_nonneg zero_le_one hc_pos.le
  have hsub_nonneg : 0 ≤ (1 - c : ℝ) := sub_nonneg.mpr hc_lt_one.le
  have hpowX :
      CFC.rpow (CFC.rpow M (1 / c)) (1 - c) =
        CFC.rpow M ((1 / c) * (1 - c)) :=
    cMatrix_rpow_rpow_of_nonneg hM hinv_nonneg hsub_nonneg rfl
  have hMone : CFC.rpow M (1 : ℝ) = M :=
    CFC.rpow_one M (ha := Matrix.nonneg_iff_posSemidef.mpr hM)
  have hadd :
      (1 : ℝ) + (1 / c) * (1 - c) = 1 / c := by
    field_simp [hc_pos.ne']
    ring
  have hmul :
      M * CFC.rpow M ((1 / c) * (1 - c)) =
        CFC.rpow M (1 / c) := by
    calc
      M * CFC.rpow M ((1 / c) * (1 - c))
          = CFC.rpow M (1 : ℝ) *
              CFC.rpow M ((1 / c) * (1 - c)) := by rw [hMone]
      _ = CFC.rpow M ((1 : ℝ) + (1 / c) * (1 - c)) :=
          cMatrix_rpow_mul_rpow_of_nonneg hM zero_le_one
            (mul_nonneg hinv_nonneg hsub_nonneg)
      _ = CFC.rpow M (1 / c) := by rw [hadd]
  have hfirst :
      (((star K * CFC.rpow σ c * K) *
          CFC.rpow (CFC.rpow (star K * CFC.rpow σ c * K) (1 / c))
            (1 - c)).trace).re =
        epsteinTraceTerm K σ c := by
    change ((M * CFC.rpow (CFC.rpow M (1 / c)) (1 - c)).trace).re =
      epsteinTraceTerm K σ c
    rw [hpowX, hmul]
    rfl
  have hoptimizerTrace :
      ((CFC.rpow (star K * CFC.rpow σ c * K) (1 / c)).trace).re =
        epsteinTraceTerm K σ c := by
    rfl
  unfold epsteinDualObjective
  rw [hfirst, hoptimizerTrace]
  field_simp [hc_pos.ne']
  ring
