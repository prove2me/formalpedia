-- Prove2me | solution 1 for QIT.State.sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:47:21.507581+00:00
-- url     : https://prove2.me/submissions/aa308d5b-ea00-41e2-9d2b-88d09c1ef91f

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
import Theorems.hex_eb.hex_f8.Thm_QIT_State_sandwichedRenyiWeightedTraceFamily_left_bound_of_traceNorm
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





































































































theorem sandwichedRenyiBeigiDualPath_star_mul_self_of_re_eq_zero
    {B : CMatrix b} (hB : B.PosDef) (q : ℝ) {z : ℂ} (hz : z.re = 0) :
    star (sandwichedRenyiBeigiDualPath B hB q z) *
        sandwichedRenyiBeigiDualPath B hB q z = 1 := by
  have hexp_re : (-(2 * (q : ℂ) * z)).re = 0 := by
    simp [hz]
  simpa [sandwichedRenyiBeigiDualPath] using
    cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hB (z := -(2 * (q : ℂ) * z))
      hexp_re















section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness













































































































































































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

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    (α q C : ℝ)
    (hAtrace : ∀ z : ℂ, z.re = 0 →
      traceNorm (sandwichedRenyiBeigiNormalizedInputPath A hA α C z) ≤ C) :
    ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤ C := by
  intro z hzmem
  have hz : z.re = 0 := by simpa using hzmem
  have hS : Matrix.conjTranspose (cMatrixPosDefComplexPower σ.matrix hσ (-z)) *
      cMatrixPosDefComplexPower σ.matrix hσ (-z) = 1 := by
    have hneg : (-z).re = 0 := by simp [hz]
    simpa using cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hσ hneg
  have hT : Matrix.conjTranspose (cMatrixPosDefComplexPower τ.matrix hτ z) *
      cMatrixPosDefComplexPower τ.matrix hτ z = 1 := by
    simpa using cMatrixPosDefComplexPower_star_mul_self_of_re_eq_zero hτ hz
  have hBcontraction :
      Matrix.conjTranspose (sandwichedRenyiBeigiDualPath B hB q z) *
          sandwichedRenyiBeigiDualPath B hB q z ≤ 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (show star (sandwichedRenyiBeigiDualPath B hB q z) *
          sandwichedRenyiBeigiDualPath B hB q z ≤ 1 from by
        rw [sandwichedRenyiBeigiDualPath_star_mul_self_of_re_eq_zero hB q hz])
  exact sandwichedRenyiWeightedTraceFamily_left_bound_of_traceNorm
    σ hσ τ hτ K hTP
    (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
    (sandwichedRenyiBeigiDualPath B hB q) C z
    hS hT hBcontraction (hAtrace z hz)
