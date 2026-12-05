-- Prove2me | solution 1 for QIT.MatrixMap.cMatrix_l2OperatorNorm_le_one_of_conjTranspose_mul_self_le_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:07.90435+00:00
-- url     : https://prove2.me/submissions/0af6db4d-bc40-43fb-bf31-3395f5c2a324

import Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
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

attribute [local instance] QIT.MatrixMap.cMatrixNonUnitalCStarAlgebraForEndpoint QIT.MatrixMap.cMatrixCStarAlgebraForEndpoint

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/
















/-!
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































namespace MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator





/-- The L2-operator norm of the finite matrix identity is at most one.

The nonempty case has equality, but the inequality is the endpoint fact that is
valid without adding a `Nonempty` assumption on the finite index type. -/
theorem cMatrix_l2OperatorNorm_one_le :
    ‖(1 : CMatrix a)‖ ≤ (1 : ℝ) := by
  rw [Matrix.cstar_norm_def]
  simpa using
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ a))















end L2OperatorEndpoint





















end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace Classical









end Classical

namespace State

























end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/
















/-!
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































open QIT
open QIT.MatrixMap



open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1600000 in
theorem solution
    (X : CMatrix a) (hX : Matrix.conjTranspose X * X ≤ 1) :
    ‖X‖ ≤ (1 : ℝ) := by
  have hpos : 0 ≤ Matrix.conjTranspose X * X := by
    exact Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.posSemidef_conjTranspose_mul_self X)
  have hnorm_sq_le_norm_one :
      ‖Matrix.conjTranspose X * X‖ ≤ ‖(1 : CMatrix a)‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le hpos hX
  have hnorm_one_le : ‖(1 : CMatrix a)‖ ≤ (1 : ℝ) :=
    cMatrix_l2OperatorNorm_one_le
  have hnorm_sq_le_one : ‖Matrix.conjTranspose X * X‖ ≤ (1 : ℝ) :=
    hnorm_sq_le_norm_one.trans hnorm_one_le
  have hnorm_eq :
      ‖Matrix.conjTranspose X * X‖ = ‖X‖ * ‖X‖ := by
    simpa [Matrix.star_eq_conjTranspose] using
      (CStarRing.norm_star_mul_self (x := X))
  have hmul : ‖X‖ * ‖X‖ ≤ (1 : ℝ) := by
    rwa [hnorm_eq] at hnorm_sq_le_one
  have hsq : ‖X‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    simpa [pow_two] using hmul
  exact (sq_le_sq₀ (norm_nonneg X) zero_le_one).1 hsq
