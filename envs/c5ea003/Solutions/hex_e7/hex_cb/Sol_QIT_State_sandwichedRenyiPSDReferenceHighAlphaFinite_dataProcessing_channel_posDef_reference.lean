-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_posDef_reference
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:53:11.958242+00:00
-- url     : https://prove2.me/submissions/83118642-5a40-4e5c-8b58-d83e6c9d3913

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
import Theorems.hex_1b.hex_80.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_stateReference_posDef
import Theorems.hex_7b.hex_8d.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaFinite_real_smul_reference
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Quantum Renyi divergences

Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
tensor-power additivity under `State.prod` (Kronecker product). This is the
FQAEP engine layer — the Renyi family is the workhorse of the finite-N AEP
and one-shot decoupling bounds.

The definitions expose positive-definite input witnesses and order-domain
witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
computationally used by `CFC.rpow`, but they keep downstream theorem
statements aligned with the mathematical domain.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

















namespace Classical



end Classical

namespace State







































/-- The normalized state associated to a positive-definite reference remains
positive definite. -/
theorem stateOfPosDefReference_posDef [Nonempty a] (σ : CMatrix a)
    (hσ : σ.PosDef) :
    (stateOfPosDefReference σ hσ).matrix.PosDef := by
  have htr_pos : 0 < σ.trace.re :=
    (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
  simpa [stateOfPosDefReference] using Matrix.PosDef.smul hσ (inv_pos.mpr htr_pos)





















































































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
    {b : Type v} [Fintype b] [DecidableEq b] [Nonempty a]
    (ρ : State a) {σ : CMatrix a} (Φ : Channel a b)
    (hσ : σ.PosDef)
    (hσΦ : (Φ.map σ).PosDef)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaFinite
        (Φ.applyState ρ) (Φ.map σ) hσΦ.posSemidef α ≤
      sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ.posSemidef α := by
  classical
  let lambda : ℝ := (σ.trace.re)⁻¹
  have htr_pos : 0 < σ.trace.re :=
    (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hσ)).1
  have hlambda_pos : 0 < lambda := by
    exact inv_pos.mpr htr_pos
  let σ₀ : State a := stateOfPosDefReference σ hσ
  have hσ₀ : σ₀.matrix.PosDef := by
    simpa [σ₀] using stateOfPosDefReference_posDef σ hσ
  have hmap :
      (Φ.applyState σ₀).matrix = lambda • Φ.map σ := by
    change Φ.map (lambda • σ : CMatrix a) = lambda • Φ.map σ
    change Φ.map (((lambda : ℝ) : ℂ) • σ) =
      (((lambda : ℝ) : ℂ) • Φ.map σ)
    simp [lambda]
  have hσ₀Φ : (Φ.applyState σ₀).matrix.PosDef := by
    rw [hmap]
    exact Matrix.PosDef.smul hσΦ hlambda_pos
  have hDPI :=
    sandwichedRenyiPSDReferenceHighAlphaFinite_dataProcessing_channel_stateReference_posDef
      ρ σ₀ Φ hσ₀ hσ₀Φ α hα
  have hin :
      sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ₀.matrix σ₀.pos α =
        sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ.posSemidef α -
          log2 lambda := by
    simpa [σ₀, lambda, stateOfPosDefReference] using
      sandwichedRenyiPSDReferenceHighAlphaFinite_real_smul_reference
        ρ hσ hlambda_pos α hα
  have hout :
      sandwichedRenyiPSDReferenceHighAlphaFinite
          (Φ.applyState ρ) (Φ.applyState σ₀).matrix
          (Φ.applyState σ₀).pos α =
        sandwichedRenyiPSDReferenceHighAlphaFinite
            (Φ.applyState ρ) (Φ.map σ) hσΦ.posSemidef α -
          log2 lambda := by
    simpa [hmap, lambda] using
      sandwichedRenyiPSDReferenceHighAlphaFinite_real_smul_reference
        (Φ.applyState ρ) hσΦ hlambda_pos α hα
  have hshift :
      sandwichedRenyiPSDReferenceHighAlphaFinite
          (Φ.applyState ρ) (Φ.map σ) hσΦ.posSemidef α - log2 lambda ≤
        sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ.posSemidef α -
          log2 lambda := by
    simpa [hin, hout] using hDPI
  linarith
