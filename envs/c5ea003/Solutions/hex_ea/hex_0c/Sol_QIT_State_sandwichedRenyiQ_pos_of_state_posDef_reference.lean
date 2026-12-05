-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_pos_of_state_posDef_reference
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:57.473143+00:00
-- url     : https://prove2.me/submissions/c1a92383-e233-4422-89ce-9626d4a7d663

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
import Theorems.hex_ff.hex_22.Thm_QIT_State_sandwichedRenyiQInner_eq_zero_iff_left_eq_zero_of_sigma_posDef
import Theorems.hex_d4.hex_85.Thm_QIT_psdTracePower_pos_of_ne_zero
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









































































































































































































































































































end State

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
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosDef)
    (α : ℝ) :
    0 < sandwichedRenyiQ ρ.matrix σ ρ.pos hσ.posSemidef α := by
  have hρ_ne : ρ.matrix ≠ 0 := by
    intro hρ_zero
    have htrace_zero : ρ.matrix.trace = 0 := by
      rw [hρ_zero]
      simp
    have hone_zero : (1 : ℂ) = 0 := by
      rw [ρ.trace_eq_one] at htrace_zero
      exact htrace_zero
    exact one_ne_zero hone_zero
  have hinner_ne : sandwichedRenyiQInner ρ.matrix σ α ≠ 0 := by
    intro hinner_zero
    have hρ_zero :
        ρ.matrix = 0 :=
      (sandwichedRenyiQInner_eq_zero_iff_left_eq_zero_of_sigma_posDef
        (ρ := ρ.matrix) (σ := σ) hσ α).mp hinner_zero
    exact hρ_ne hρ_zero
  rw [sandwichedRenyiQ_eq_psdTracePower_QInner ρ.pos hσ.posSemidef α]
  exact psdTracePower_pos_of_ne_zero
    (sandwichedRenyiQInner ρ.matrix σ α)
    (sandwichedRenyiQInner_posSemidef ρ.pos hσ.posSemidef α) hinner_ne
