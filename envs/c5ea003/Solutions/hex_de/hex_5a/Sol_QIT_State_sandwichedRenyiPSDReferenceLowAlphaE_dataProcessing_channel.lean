-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceLowAlphaE_dataProcessing_channel
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:37.545768+00:00
-- url     : https://prove2.me/submissions/43848062-0b1d-4c5e-8c99-f2c920af7dfc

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
import Theorems.hex_36.hex_68.Thm_QIT_State_sandwichedRenyiPSDReferenceLowAlphaRegularizedCurves_eventually_le
import Theorems.hex_1c.hex_44.Thm_QIT_State_sandwichedRenyiPSDReferenceLowAlpha_regularizationLimitGate
import Theorems.hex_05.hex_cd.Thm_QIT_State_sandwichedRenyiQ_dataProcessing_channel_reference_of_half_lt_lt_one
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement

















/-- Definition bridge from matrix-level `sandwichedRenyiQ` to the PSD trace
power used by the Schatten variational API. -/
theorem sandwichedRenyiQ_eq_psdTracePower_QInner
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ) :
    sandwichedRenyiQ ρ σ hρ hσ α =
      psdTracePower (sandwichedRenyiQInner ρ σ α)
        (sandwichedRenyiQInner_posSemidef hρ hσ α) α := by
  unfold sandwichedRenyiQ sandwichedRenyiQInner psdTracePower
  rfl





/-- The PSD-friendly low-`α` `Q` functional is nonnegative on PSD inputs. -/
theorem sandwichedRenyiQ_nonneg
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ) :
    0 ≤ sandwichedRenyiQ ρ σ hρ hσ α := by
  rw [sandwichedRenyiQ_eq_psdTracePower_QInner hρ hσ α]
  exact psdTracePower_nonneg
    (sandwichedRenyiQInner ρ σ α)
    (sandwichedRenyiQInner_posSemidef hρ hσ α) α



































































































































































































































































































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















/-! ### Source regularization surface for singular PSD references -/

































































































/-- If a regularized source-facing singular-reference gate has pointwise
regularized DPI near `0+`, then the limiting singular-reference quantities
inherit the DPI inequality.

This is the exact order-theoretic handoff still needed after source
regularization: all analytic content is in the two convergence assumptions and
the eventual regularized inequality. -/
theorem sandwichedRenyiReferenceRegularizationLimitGate.le_of_eventually_le
    {regularizedIn regularizedOut : ℝ → ℝ} {DIn DOut : ℝ}
    (hgate :
      sandwichedRenyiReferenceRegularizationLimitGate
        regularizedIn regularizedOut DIn DOut)
    (hle : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      regularizedOut ε ≤ regularizedIn ε) :
    DOut ≤ DIn :=
  le_of_tendsto_of_tendsto hgate.2 hgate.1 hle











/-- Source-regularization proof of strict low-`α` DPI for the finite PSD
reference branch.

This packages the Gour/Frank--Lieb `Q`-functional DPI in the same shape as the
singular-reference source proof: prove the inequality for the regularized
references `σ + εI`, take `ε → 0+`, and use the finite low-`α` limit gate. -/
theorem sandwichedRenyiPSDReferenceLowAlpha_dataProcessing_channel_of_sourceRegularization
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hQpos : 0 < sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α) :
    sandwichedRenyiPSDReferenceLowAlpha
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceLowAlpha ρ σ hσ α := by
  exact
    sandwichedRenyiReferenceRegularizationLimitGate.le_of_eventually_le
      (sandwichedRenyiPSDReferenceLowAlpha_regularizationLimitGate
        ρ hσ Φ α hα_half hα_lt_one hQpos)
      (sandwichedRenyiPSDReferenceLowAlphaRegularizedCurves_eventually_le
        ρ hσ Φ α hα_half hα_lt_one)







/-- If the strict low-`α` PSD-reference `Q` value is nonzero, it is positive. -/
theorem sandwichedRenyiQ_pos_of_ne_zero
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ)
    (hQne : sandwichedRenyiQ ρ σ hρ hσ α ≠ 0) :
    0 < sandwichedRenyiQ ρ σ hρ hσ α := by
  have hQnonneg := sandwichedRenyiQ_nonneg hρ hσ α
  rcases lt_or_eq_of_le hQnonneg with hQpos | hQzero
  · exact hQpos
  · exact False.elim (hQne hQzero.symm)































































































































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
    sandwichedRenyiPSDReferenceLowAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceLowAlphaE ρ σ hσ α := by
  by_cases hQin_zero : sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α = 0
  · simp [sandwichedRenyiPSDReferenceLowAlphaE, hQin_zero]
  · have hQin_pos :
        0 < sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α :=
      sandwichedRenyiQ_pos_of_ne_zero ρ.pos hσ α hQin_zero
    have hQmono :
        sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α ≤
          sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
            (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α :=
      sandwichedRenyiQ_dataProcessing_channel_reference_of_half_lt_lt_one
        ρ hσ Φ α hα_half hα_lt_one
    have hQout_pos :
        0 < sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
          (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α :=
      lt_of_lt_of_le hQin_pos hQmono
    have hQout_ne :
        sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
          (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α ≠ 0 :=
      ne_of_gt hQout_pos
    have hDPI :
        sandwichedRenyiPSDReferenceLowAlpha
            (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
          sandwichedRenyiPSDReferenceLowAlpha ρ σ hσ α :=
      sandwichedRenyiPSDReferenceLowAlpha_dataProcessing_channel_of_sourceRegularization
        ρ hσ Φ α hα_half hα_lt_one hQin_pos
    simp [sandwichedRenyiPSDReferenceLowAlphaE, hQin_zero, hQout_ne,
      EReal.coe_le_coe_iff, hDPI]
