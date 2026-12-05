-- Prove2me | Theorems.hex_d7.hex_ea.Thm_QIT_State_sandwichedRenyiInner_tracePower_le_of_one_lt_channel
-- name    : QIT.State.sandwichedRenyiInner_tracePower_le_of_one_lt_channel
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:51:44.120941+00:00
-- url     : https://prove2.me/theorems/d7ea53e1-c021-556d-b39f-9096ee60d4d1
-- title:
--   α > 1 Beigi-route trace-power contraction for arbitrary input states and
-- statement:
--   α > 1 Beigi-route trace-power contraction for arbitrary input states and
--   positive-definite references.
--
--   This is the numeric core behind the logarithmic high-`α` DPI.  Unlike the
--   real-valued `sandwichedRenyi` wrapper below, it does not require the input
--   state or the output state to be positive definite; the new positivity side
--   conditions come only from the positive-definite references.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/RenyiDPI/HighAlpha.lean#L4830-L4879

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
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

theorem QIT.State.sandwichedRenyiInner_tracePower_le_of_one_lt_channel
    (ρ σ : State a) (Φ : Channel a b)
    (hσ : σ.matrix.PosDef)
    (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α : ℝ) (hα_gt_one : 1 < α) :
    psdTracePower (sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α)
        (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α) α ≤
      psdTracePower (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) α := by sorry
