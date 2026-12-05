-- Prove2me | solution 1 for QIT.State.frankLiebSourceWitness_rpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:47:21.250067+00:00
-- url     : https://prove2.me/submissions/73f63867-3dac-4b16-a10b-7cf937240a2b

import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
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
import Theorems.hex_13.hex_71.Thm_QIT_cMatrix_rpow_posDef_of_posDef
import Theorems.hex_22.hex_48.Thm_QIT_cMatrix_rpow_real_smul_posSemidef_schatten
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]










































/-- Power-of-power reduction for positive-definite matrices and arbitrary
real exponents.

This is the positive-definite counterpart of
`cMatrix_rpow_rpow_of_nonneg`; it is needed for the Gour/Frank--Lieb
low-`α` Young optimizer, where the relevant exponent is negative. -/
theorem cMatrix_rpow_rpow_of_posDef
    {A : CMatrix a} (hA : A.PosDef)
    {r t s : ℝ} (hr_ne : r ≠ 0) (hrt : r * t = s) :
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A s := by
  calc
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A (r * t) := by
      exact CFC.rpow_rpow A r t hr_ne
        (ha := Matrix.PosDef.isStrictlyPositive hA)
    _ = CFC.rpow A s := by
      rw [hrt]





































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement





/-- In the strict low-`alpha` Frank--Lieb range, the Epstein exponent
`c = (1 - alpha) / alpha` is positive. -/
theorem sandwichedRenyiQ_frankLiebExponent_pos
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    0 < (1 - α) / α := by
  have hα_pos : 0 < α := by linarith
  exact div_pos (sub_pos.mpr hα_lt_one) hα_pos

















































/-- The inner matrix in Gour's source-shaped sigma term is positive
definite for positive-definite `σ` and `H`. -/
theorem frankLiebSourceSigmaTerm_inner_posDef
    {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef) (c : ℝ) :
    let D : CMatrix a := CFC.rpow σ (-(c / 2))
    (D * H * D).PosDef := by
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  have hD : D.PosDef := by
    simpa [D] using cMatrix_rpow_posDef_of_posDef hσ (-(c / 2))
  have hDstar : star D = D := hD.isHermitian.eq
  have hconj : (D * H * star D).PosDef := by
    rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hD.isUnit]
    exact hH
  rwa [hDstar] at hconj

/-- Gour's source-shaped sigma term is positive on positive-definite inputs. -/
theorem frankLiebSourceSigmaTerm_pos
    [Nonempty a] {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef) (c : ℝ) :
    0 < frankLiebSourceSigmaTerm σ H c := by
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  have hinner : (D * H * D).PosDef := by
    simpa [D] using frankLiebSourceSigmaTerm_inner_posDef
      (a := a) (σ := σ) (H := H) hσ hH c
  have hpow : (CFC.rpow (D * H * D) (-(1 / c))).PosDef :=
    cMatrix_rpow_posDef_of_posDef hinner (-(1 / c))
  exact (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hpow)).1

































































































































































































































































end State

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    [Nonempty a] {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef)
    {α c : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hc : c = (1 - α) / α) :
    let D : CMatrix a := CFC.rpow σ (-(c / 2))
    let W : CMatrix a := D * H * D
    let y : ℝ := frankLiebSourceSigmaTerm σ H c
    let Y : CMatrix a := CFC.rpow W (-(1 / c))
    CFC.rpow ((y⁻¹ : ℝ) • Y : CMatrix a) (1 - 1 / α) =
      (y ^ c : ℝ) • W := by
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  let W : CMatrix a := D * H * D
  let y : ℝ := frankLiebSourceSigmaTerm σ H c
  let Y : CMatrix a := CFC.rpow W (-(1 / c))
  have hα_pos : 0 < α := by linarith
  have hc_pos : 0 < c := by
    rw [hc]
    exact sandwichedRenyiQ_frankLiebExponent_pos hα_half hα_lt_one
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hy_pos : 0 < y := by
    simpa [y] using frankLiebSourceSigmaTerm_pos
      (a := a) (σ := σ) (H := H) hσ hH c
  have hW : W.PosDef := by
    simpa [W, D] using frankLiebSourceSigmaTerm_inner_posDef
      (a := a) (σ := σ) (H := H) hσ hH c
  have hY : Y.PosSemidef := by
    simpa [Y] using cMatrix_rpow_posSemidef (A := W) (s := -(1 / c)) hW.posSemidef
  have hscale_nonneg : 0 ≤ y⁻¹ := inv_nonneg.mpr hy_pos.le
  have hexp : 1 - 1 / α = -c := by
    rw [hc]
    field_simp [ne_of_gt hα_pos]
    ring
  have hYpow : CFC.rpow Y (1 - 1 / α) = W := by
    have hr_ne : (-(1 / c) : ℝ) ≠ 0 := by
      exact neg_ne_zero.mpr (one_div_ne_zero hc_ne)
    have hrt : (-(1 / c) : ℝ) * (1 - 1 / α) = (1 : ℝ) := by
      rw [hexp]
      field_simp [hc_ne]
    calc
      CFC.rpow Y (1 - 1 / α) =
          CFC.rpow W (1 : ℝ) := by
            simpa [Y] using
              cMatrix_rpow_rpow_of_posDef (A := W) hW hr_ne hrt
      _ = W := by
            exact CFC.rpow_one W
              (ha := Matrix.nonneg_iff_posSemidef.mpr hW.posSemidef)
  have hscale :
      y⁻¹ ^ (1 - 1 / α) = y ^ c := by
    rw [hexp]
    rw [Real.inv_rpow hy_pos.le]
    rw [Real.rpow_neg hy_pos.le]
    simp
  calc
    CFC.rpow ((y⁻¹ : ℝ) • Y : CMatrix a) (1 - 1 / α) =
        (y⁻¹ ^ (1 - 1 / α) : ℝ) • CFC.rpow Y (1 - 1 / α) := by
          exact cMatrix_rpow_real_smul_posSemidef_schatten hY hscale_nonneg
    _ = (y ^ c : ℝ) • W := by
          rw [hscale, hYpow]
