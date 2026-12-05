-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceE_dataProcessing_channel_of_half_le_lt_one_or_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:37.621392+00:00
-- url     : https://prove2.me/submissions/33623ef2-3c7d-4b92-ae32-9cda03938f7f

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
import Theorems.hex_99.hex_d2.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_supported
import Theorems.hex_de.hex_5a.Thm_QIT_State_sandwichedRenyiPSDReferenceLowAlphaE_dataProcessing_channel
import Theorems.hex_b0.hex_a6.Thm_QIT_State_sandwichedRenyiPSDReferenceLowAlphaE_dataProcessing_channel_half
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

























































































































































































/-- If the input high-`α` support condition fails, the extended-real
PSD-reference DPI is immediate because the input value is `+∞`.

The supported finite branch is the remaining high-`α` PSD task; this theorem
separates the source-domain split from that finite-branch inequality. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_not_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hSupport : ¬ Matrix.Supports ρ.matrix σ) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  simp [sandwichedRenyiPSDReferenceHighAlphaE, hSupport]

/-- Channel preservation of the finite high-`α` support domain, expressed in
the source-facing PSD-reference branch.

Once the input finite branch is available (`ρ ≪ σ`), the output finite branch
is also in-domain (`Φρ ≪ Φσ`).  The numerical finite-branch inequality remains
the nontrivial high-`α` PSD step. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_output_supports_of_input_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Matrix.Supports (Φ.applyState ρ).matrix (Φ.map σ) :=
  channel_applyState_supports_of_supports ρ hσ Φ hSupport





/-- Handoff from the supported high-`α` finite branch to the source-facing
EReal PSD-reference branch.

After support preservation, proving the numeric finite-branch inequality is
enough to obtain the EReal DPI.  This isolates the remaining high-`α` singular
PSD work from the already solved support-domain bookkeeping. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_supported_finite_le
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hSupport : Matrix.Supports ρ.matrix σ)
    (hfinite :
      sandwichedRenyiPSDReferenceHighAlphaFinite
          (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
        sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  have hSupportOut :
      Matrix.Supports (Φ.applyState ρ).matrix (Φ.map σ) :=
    sandwichedRenyiPSDReferenceHighAlphaE_output_supports_of_input_supports
      ρ hσ Φ hSupport
  rw [sandwichedRenyiPSDReferenceHighAlphaE_eq_coe_of_supports
      (Φ.applyState ρ) (Φ.mapsPositive σ hσ) α hSupportOut,
    sandwichedRenyiPSDReferenceHighAlphaE_eq_coe_of_supports
      ρ hσ α hSupport]
  exact_mod_cast hfinite

/-- Reduction of high-`α` PSD-reference DPI to the supported finite branch.

The source convention splits high-`α` singular references by support.  The
unsupported input branch is automatic (`+∞` on the right), and the supported
branch is reduced to the numeric finite-branch inequality after channel
support preservation. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_finite_branch
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ)
    (hfinite :
      Matrix.Supports ρ.matrix σ →
        sandwichedRenyiPSDReferenceHighAlphaFinite
            (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
          sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  by_cases hSupport : Matrix.Supports ρ.matrix σ
  · exact
      sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_supported_finite_le
        ρ hσ Φ α hSupport (hfinite hSupport)
  · exact
      sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_not_supports
        ρ hσ Φ α hSupport































/-- High-`α` EReal PSD-reference DPI for arbitrary PSD references.

The unsupported branch is handled by the source convention `+∞`; the
supported finite branch is the support-compression theorem above. -/
theorem sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  refine
    sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel_of_finite_branch
      ρ hσ Φ α ?_
  intro hSupport
  exact
    sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_supported
      ρ hσ Φ α hα hSupport

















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
    (α : ℝ) (hα_range : (1 / 2 ≤ α ∧ α < 1) ∨ 1 < α) :
    sandwichedRenyiPSDReferenceE
        (Φ.applyState ρ) (Φ.map σ) (Φ.mapsPositive σ hσ) α ≤
      sandwichedRenyiPSDReferenceE ρ σ hσ α := by
  by_cases hlt : α < 1
  · rw [sandwichedRenyiPSDReferenceE_eq_lowAlphaE_of_lt_one _ _ hlt,
      sandwichedRenyiPSDReferenceE_eq_lowAlphaE_of_lt_one _ _ hlt]
    rcases hα_range with hlow | hhigh
    · rcases hlow with ⟨hhalf, hlt_one⟩
      by_cases hEq : α = 1 / 2
      · subst α
        exact sandwichedRenyiPSDReferenceLowAlphaE_dataProcessing_channel_half
          ρ hσ Φ
      · have hhalf_strict : 1 / 2 < α := lt_of_le_of_ne hhalf (Ne.symm hEq)
        exact
          sandwichedRenyiPSDReferenceLowAlphaE_dataProcessing_channel
            ρ hσ Φ α hhalf_strict hlt_one
    · linarith
  · rcases hα_range with hlow | hhigh
    · linarith
    · rw [sandwichedRenyiPSDReferenceE_eq_highAlphaE_of_one_lt _ _ hhigh,
        sandwichedRenyiPSDReferenceE_eq_highAlphaE_of_one_lt _ _ hhigh]
      exact
        sandwichedRenyiPSDReferenceHighAlphaE_dataProcessing_channel
          ρ hσ Φ α hhigh
