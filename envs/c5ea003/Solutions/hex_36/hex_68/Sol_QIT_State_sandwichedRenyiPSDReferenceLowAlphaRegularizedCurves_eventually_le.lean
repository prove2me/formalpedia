-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceLowAlphaRegularizedCurves_eventually_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:37.806234+00:00
-- url     : https://prove2.me/submissions/67e8a79e-5052-4d90-9f10-249bd30e5615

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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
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
import Theorems.hex_44.hex_c1.Thm_QIT_State_sandwichedRenyiPSDReferenceLowAlpha_dataProcessing_channel
import Theorems.hex_ea.hex_0c.Thm_QIT_State_sandwichedRenyiQ_pos_of_state_posDef_reference
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement















/-! ### Source regularization surface for singular PSD references -/













omit [Fintype a] in
/-- The source regularization of a PSD reference is positive definite for
strictly positive regularization parameter. -/
theorem sandwichedRenyiReferenceRegularization_posDef
    {σ : CMatrix a} (hσ : σ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (sandwichedRenyiReferenceRegularization σ ε).PosDef := by
  simpa [sandwichedRenyiReferenceRegularization] using
    cMatrix_posSemidef_add_pos_smul_one_posDef hσ hε







































































































































































































































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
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















/-! ### Source regularization surface for singular PSD references -/

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve ρ hσ Φ α ε ≤
        sandwichedRenyiPSDReferenceLowAlphaRegularizedInputCurve ρ hσ α ε := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_nonneg : 0 ≤ ε := le_of_lt hε
  have hσreg_psd :
      (sandwichedRenyiReferenceRegularization σ ε).PosSemidef :=
    sandwichedRenyiReferenceRegularization_posSemidef hσ hε_nonneg
  have hσreg_pd :
      (sandwichedRenyiReferenceRegularization σ ε).PosDef :=
    sandwichedRenyiReferenceRegularization_posDef hσ hε
  have hQpos :
      0 < sandwichedRenyiQ ρ.matrix
        (sandwichedRenyiReferenceRegularization σ ε)
        ρ.pos hσreg_psd α :=
    sandwichedRenyiQ_pos_of_state_posDef_reference ρ hσreg_pd α
  have hDPI :=
    sandwichedRenyiPSDReferenceLowAlpha_dataProcessing_channel
      ρ hσreg_psd Φ α hα_half hα_lt_one hQpos
  simpa [sandwichedRenyiPSDReferenceLowAlphaRegularizedInputCurve,
    sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve, hε_nonneg]
    using hDPI
