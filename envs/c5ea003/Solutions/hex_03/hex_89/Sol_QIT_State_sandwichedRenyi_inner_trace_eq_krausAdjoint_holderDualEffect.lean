-- Prove2me | solution 1 for QIT.State.sandwichedRenyi_inner_trace_eq_krausAdjoint_holderDualEffect
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:41.290021+00:00
-- url     : https://prove2.me/submissions/3f954af6-efce-4efc-91e8-0046917e3a3d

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

theorem solution
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (ρ σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (B : CMatrix b) (α : ℝ) :
    ((sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α * B).trace).re =
      (ρ.matrix *
        MatrixMap.krausAdjoint K
          (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)).trace.re := by
  let s : ℝ := (1 - α) / (2 * α)
  let C : CMatrix b := CFC.rpow (Φ.applyState σ).matrix s
  let X : CMatrix b := (Φ.applyState ρ).matrix
  have hcycle :
      ((sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α * B).trace) =
        (X * sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α).trace := by
    change (((C * X * C) * B).trace) = (X * (C * B * C)).trace
    calc
      ((C * X * C) * B).trace = ((C * X) * (C * B)).trace := by
        congr 1
        noncomm_ring
      _ = (((C * B) * C) * X).trace := by
        exact Matrix.trace_mul_cycle C X (C * B)
      _ = (X * (C * B * C)).trace := by
        rw [Matrix.trace_mul_comm]
  have hdual :
      (X * sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α).trace =
        (ρ.matrix *
          MatrixMap.krausAdjoint K
            (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)).trace := by
    change ((Φ.map ρ.matrix) *
        sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α).trace =
      (ρ.matrix *
        MatrixMap.krausAdjoint K
          (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)).trace
    rw [hK]
    exact MatrixMap.ofKraus_trace_duality K ρ.matrix
      (sandwichedRenyiHolderDualEffect (Φ.applyState σ) B α)
  exact congrArg Complex.re (hcycle.trans hdual)
