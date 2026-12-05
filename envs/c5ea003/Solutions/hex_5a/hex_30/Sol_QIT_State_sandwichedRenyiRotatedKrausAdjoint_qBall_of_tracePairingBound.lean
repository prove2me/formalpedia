-- Prove2me | solution 1 for QIT.State.sandwichedRenyiRotatedKrausAdjoint_qBall_of_tracePairingBound
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:51:22.434458+00:00
-- url     : https://prove2.me/submissions/87996c5e-b407-4634-9d11-9e6fdf583524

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
import Theorems.hex_f4.hex_ab.Thm_QIT_psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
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

theorem solution
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (τ : State b) (α q : ℝ) (hpq : α.HolderConjugate q)
    {B : CMatrix b} (hB : B.PosSemidef)
    (hbound : ∀ A : CMatrix a, ∀ hA : A.PosSemidef,
      (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) *
          B).trace).re ≤ psdSchattenPNorm A hA ⟨α, hpq.pos⟩) :
    psdTracePower
        (MatrixMap.krausAdjoint (sandwichedRenyiRotatedKraus σ τ K α) B)
        (MatrixMap.krausAdjoint_mapsPositive
          (sandwichedRenyiRotatedKraus σ τ K α) B hB) q ≤
      1 := by
  let L : κ → Matrix b a ℂ := sandwichedRenyiRotatedKraus σ τ K α
  exact
    psdTracePower_le_one_of_trace_mul_le_psdSchattenPNorm
      (MatrixMap.krausAdjoint_mapsPositive L B hB) hpq
      (fun A hA => by
        have hdual := MatrixMap.ofKraus_trace_duality L A B
        have htrace :
            ((A * MatrixMap.krausAdjoint L B).trace).re =
              (((MatrixMap.ofKraus L A) * B).trace).re :=
          (congrArg Complex.re hdual).symm
        rw [htrace]
        exact hbound A hA)
