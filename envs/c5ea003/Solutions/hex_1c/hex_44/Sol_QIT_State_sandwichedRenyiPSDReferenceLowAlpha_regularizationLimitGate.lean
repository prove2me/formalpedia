-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceLowAlpha_regularizationLimitGate
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:44.935386+00:00
-- url     : https://prove2.me/submissions/270248e5-66fd-4390-8d91-fde4cef7fecb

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
import Theorems.hex_ba.hex_c6.Thm_QIT_State_sandwichedRenyiPSDReferenceLowAlphaRegularizedInputCurve_tendsto
import Theorems.hex_6b.hex_50.Thm_QIT_State_sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve_tendsto
import Theorems.hex_05.hex_cd.Thm_QIT_State_sandwichedRenyiQ_dataProcessing_channel_reference_of_half_lt_lt_one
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
    (α : ℝ) (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hQpos : 0 < sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α) :
    sandwichedRenyiReferenceRegularizationLimitGate
      (sandwichedRenyiPSDReferenceLowAlphaRegularizedInputCurve ρ hσ α)
      (sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve ρ hσ Φ α)
      (sandwichedRenyiPSDReferenceLowAlpha ρ σ hσ α)
      (sandwichedRenyiPSDReferenceLowAlpha
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α) := by
  have hQ :=
    sandwichedRenyiQ_dataProcessing_channel_reference_of_half_lt_lt_one
      ρ hσ Φ α hα_half hα_lt_one
  have hQout_pos :
      0 < sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
        (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α :=
    lt_of_lt_of_le hQpos hQ
  exact
    ⟨sandwichedRenyiPSDReferenceLowAlphaRegularizedInputCurve_tendsto
        ρ hσ α hα_half hα_lt_one hQpos,
      sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve_tendsto
        ρ hσ Φ α hα_half hα_lt_one hQout_pos⟩
