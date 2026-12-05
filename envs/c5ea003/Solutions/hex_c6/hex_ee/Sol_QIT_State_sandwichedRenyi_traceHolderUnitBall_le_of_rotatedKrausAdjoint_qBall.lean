-- Prove2me | solution 1 for QIT.State.sandwichedRenyi_traceHolderUnitBall_le_of_rotatedKrausAdjoint_qBall
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:48.771402+00:00
-- url     : https://prove2.me/submissions/f0d5f43e-ebcd-4b8f-8a25-6df570129137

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
import Theorems.hex_8a.hex_0d.Thm_QIT_State_sandwichedRenyiKrausAdjointInputWitness_eq_rotatedKrausAdjoint
import Theorems.hex_e3.hex_af.Thm_QIT_State_sandwichedRenyi_inner_trace_eq_inputWitness
import Theorems.hex_66.hex_74.Thm_QIT_posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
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
    (ρ σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (α q : ℝ) (hpq : α.HolderConjugate q)
    (hrotated :
      ∀ B : CMatrix b, ∀ hB : B.PosSemidef,
        psdTracePower B hB q ≤ 1 →
          psdTracePower
            (MatrixMap.krausAdjoint
              (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B)
            (MatrixMap.krausAdjoint_mapsPositive
              (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B hB)
            q ≤ 1)
    (B : CMatrix b) (hB : B.PosSemidef)
    (hBq : psdTracePower B hB q ≤ 1) :
    ((sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α * B).trace).re ≤
      psdSchattenPNorm (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) ⟨α, hpq.pos⟩ := by
  have htrace :=
    sandwichedRenyi_inner_trace_eq_inputWitness K ρ σ Φ hK hσ B α
  have hinput_eq :=
    sandwichedRenyiKrausAdjointInputWitness_eq_rotatedKrausAdjoint
      K σ Φ B α
  rw [htrace, hinput_eq]
  exact
    posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
      (sandwichedRenyiInner_posSemidef ρ σ α)
      (MatrixMap.krausAdjoint_mapsPositive
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B hB)
      hpq (le_of_lt hpq.symm.lt)
      (hrotated B hB hBq)
