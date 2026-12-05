-- Prove2me | solution 1 for QIT.State.sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_opNorm_le_of_re_eq_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:36:14.360976+00:00
-- url     : https://prove2.me/submissions/b808e1b4-ed0a-4bad-8f71-72992323577c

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
import Theorems.hex_a2.hex_cf.Thm_QIT_MatrixMap_cMatrix_contraction_mul
import Theorems.hex_85.hex_4c.Thm_QIT_MatrixMap_cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one
import Theorems.hex_9b.hex_f9.Thm_QIT_MatrixMap_opNorm_contract_ofKraus_of_unital_on_unitBall
import Theorems.hex_d8.hex_36.Thm_QIT_State_sandwichedRenyiBeigiNormalizedInputPath_scaled_contraction_of_re_eq_neg_half
import Theorems.hex_8c.hex_3e.Thm_QIT_State_sandwichedRenyiRotatedKrausComplex_isUnital_of_re_eq_neg_half
import Theorems.hex_db.hex_6a.Thm_QIT_State_sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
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

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator





/-- Imaginary positive-definite complex powers are contractions in matrix
unit-ball form. -/
theorem cMatrixPosDefComplexPower_contraction_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosDef) {z : ℂ} (hz : z.re = 0) :
    Matrix.conjTranspose (cMatrixPosDefComplexPower A hA z) *
        cMatrixPosDefComplexPower A hA z ≤ 1 := by
  have hunit :
      Matrix.conjTranspose (cMatrixPosDefComplexPower A hA z) *
          cMatrixPosDefComplexPower A hA z = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hA hz
  rw [hunit]

/-- Left and right multiplication by the same imaginary reference power
preserves the matrix unit ball. -/
theorem cMatrixPosDefComplexPower_mul_mul_contraction_of_re_eq_zero
    {A : CMatrix a} (hA : A.PosDef) {z : ℂ} (hz : z.re = 0)
    {X : CMatrix a} (hX : Matrix.conjTranspose X * X ≤ 1) :
    Matrix.conjTranspose
        (cMatrixPosDefComplexPower A hA z * X *
          cMatrixPosDefComplexPower A hA z) *
      (cMatrixPosDefComplexPower A hA z * X *
          cMatrixPosDefComplexPower A hA z) ≤ 1 := by
  let U : CMatrix a := cMatrixPosDefComplexPower A hA z
  have hU : Matrix.conjTranspose U * U ≤ 1 :=
    cMatrixPosDefComplexPower_contraction_of_re_eq_zero hA hz
  have hUX : Matrix.conjTranspose (U * X) * (U * X) ≤ 1 :=
    MatrixMap.cMatrix_contraction_mul U X hU hX
  simpa [Matrix.mul_assoc, U] using
    MatrixMap.cMatrix_contraction_mul (U * X) U hUX hU



end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness



















open scoped Matrix.Norms.L2Operator in
/-- Operator-norm contraction on the `Re z = -1/2` endpoint of the local Beigi
interpolation family.

For the convention `L_z = τ^z K σ^{-z}`, this is the `p = ∞` boundary: the
previous lemma proves the endpoint map is unital, and finite-dimensional
Kadison-Schwarz gives contraction on the matrix unit ball. -/
theorem sandwichedRenyiRotatedKrausComplex_opNorm_contract_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ))
    {X : CMatrix a} (hX : Matrix.conjTranspose X * X ≤ 1) :
    ‖MatrixMap.ofKraus (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z) X‖ ≤
      (1 : ℝ) := by
  exact MatrixMap.opNorm_contract_ofKraus_of_unital_on_unitBall
    (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K z)
    (sandwichedRenyiRotatedKrausComplex_isUnital_of_re_eq_neg_half
      σ hσ τ hτ K hτK hz)
    hX

























































































































































end State

end

end QIT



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





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator in

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    ‖((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)‖ ≤
      (1 : ℝ) := by
  let X0 : CMatrix a :=
    ((C : ℂ)⁻¹) • sandwichedRenyiBeigiNormalizedInputPath A hA α C z
  let u : ℂ := z + ((1 / 2 : ℝ) : ℂ)
  let Uτ : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ u
  let Uσ : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-u)
  let M : CMatrix b :=
    MatrixMap.ofKraus
      (sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
        (((-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (Uσ * X0 * Uσ)
  have hu_re : u.re = 0 := by
    simp [u, hz]
  have hneg_u_re : (-u).re = 0 := by
    simp [hu_re]
  have hUτ : ‖Uτ‖ ≤ (1 : ℝ) :=
    MatrixMap.cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one Uτ
      (cMatrixPosDefComplexPower_contraction_of_re_eq_zero hτ hu_re)
  have hX0 :
      Matrix.conjTranspose X0 * X0 ≤ (1 : CMatrix a) := by
    simpa [X0] using
      sandwichedRenyiBeigiNormalizedInputPath_scaled_contraction_of_re_eq_neg_half
        hA α C hCpos hz
  have hV :
      Matrix.conjTranspose (Uσ * X0 * Uσ) * (Uσ * X0 * Uσ) ≤
        (1 : CMatrix a) :=
    cMatrixPosDefComplexPower_mul_mul_contraction_of_re_eq_zero
      hσ hneg_u_re hX0
  have hz0 : (((( -(1 / 2 : ℝ)) : ℝ) : ℂ)).re = -(1 / 2 : ℝ) := by
    norm_num
  have hMnorm : ‖M‖ ≤ (1 : ℝ) := by
    simpa [M] using
      sandwichedRenyiRotatedKrausComplex_opNorm_contract_of_re_eq_neg_half
        σ hσ τ hτ K hτK hz0 hV
  have hlinear :
      ((C : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
            (sandwichedRenyiBeigiNormalizedInputPath A hA α C z) =
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X0 := by
    simp [X0]
  have hfactor :
      sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X0 =
        Uτ * M * Uτ := by
    simpa [u, Uτ, Uσ, M] using
      sandwichedRenyiWeightedMapComplex_eq_imaginary_conj_of_re_eq_neg_half
        σ hσ τ hτ K z X0
  calc
    ‖((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)‖ =
        ‖sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z X0‖ := by
          rw [hlinear]
    _ = ‖Uτ * M * Uτ‖ := by rw [hfactor]
    _ ≤ ‖Uτ‖ * (‖M‖ * ‖Uτ‖) := by
          calc
            ‖Uτ * M * Uτ‖ ≤ ‖Uτ * M‖ * ‖Uτ‖ := norm_mul_le _ _
            _ ≤ (‖Uτ‖ * ‖M‖) * ‖Uτ‖ := by
                  exact mul_le_mul_of_nonneg_right (norm_mul_le Uτ M) (norm_nonneg Uτ)
            _ = ‖Uτ‖ * (‖M‖ * ‖Uτ‖) := by ring
    _ ≤ (1 : ℝ) := by
          have hMU : ‖M‖ * ‖Uτ‖ ≤ (1 : ℝ) * (1 : ℝ) :=
            mul_le_mul hMnorm hUτ (norm_nonneg Uτ) zero_le_one
          have hprod : ‖Uτ‖ * (‖M‖ * ‖Uτ‖) ≤ (1 : ℝ) * (1 : ℝ) :=
            mul_le_mul hUτ (by simpa using hMU)
              (mul_nonneg (norm_nonneg M) (norm_nonneg Uτ)) zero_le_one
          simpa using hprod
