-- Prove2me | solution 1 for QIT.State.marginalBC_marginalA_eq_marginalBOfABC
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:59.363439+00:00
-- url     : https://prove2.me/submissions/8c286d88-d4b2-4c55-bf58-5a91b3ac0aee

import Definitions.hex_09.hex_24.Def_QIT_Information_Entropy_StrongSubadditivity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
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
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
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
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_9e.hex_82.Thm_QIT_MatrixMap_kron_idChannel_apply_slice
import Theorems.hex_71.hex_73.Thm_QIT_State_marginalA_applyState_prod

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Strong subadditivity of quantum entropy

This module proves finite-dimensional strong subadditivity in the conditional
mutual information form [KhatriWilde2024Principles, Chapters/entropies.tex:705-711].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]







/-- Applying the channel `Tr_A ⊗ id_C` to a left-associated tripartite state
returns the `BC` marginal. -/
theorem applyState_traceOutLeft_prod_idChannel_eq_marginalBC
    (ρ : State (Prod (Prod a b) c)) :
    (((Channel.traceOutLeft a b).prod (Channel.idChannel c)).applyState ρ) =
      ρ.marginalBC := by
  apply State.ext
  ext bc bc'
  change
    MatrixMap.kron (Channel.traceOutLeft a b).map (Channel.idChannel c).map
        ρ.matrix bc bc' =
      ρ.marginalBC.matrix bc bc'
  rw [MatrixMap.kron_idChannel_apply_slice]
  simp [Channel.traceOutLeft, MatrixMap.partialTraceA, QIT.partialTraceA,
    State.marginalBC]

















end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Strong subadditivity of quantum entropy

This module proves finite-dimensional strong subadditivity in the conditional
mutual information form [KhatriWilde2024Principles, Chapters/entropies.tex:705-711].
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u v w



open QIT
open QIT.State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

theorem solution
    (ρ : State (Prod (Prod a b) c)) :
    ρ.marginalBC.marginalA = ρ.marginalBOfABC := by
  let Φ : Channel (Prod a b) b := Channel.traceOutLeft a b
  let Ψ : Channel c c := Channel.idChannel c
  let ω : State (Prod b c) := (Φ.prod Ψ).applyState ρ
  have hω : ω = ρ.marginalBC := by
    simpa [ω, Φ, Ψ] using
      State.applyState_traceOutLeft_prod_idChannel_eq_marginalBC (ρ := ρ)
  calc
    ρ.marginalBC.marginalA = ω.marginalA := by rw [hω]
    _ = Φ.applyState ρ.marginalA := by
      exact State.marginalA_applyState_prod ρ Φ Ψ
    _ = ρ.marginalBOfABC := by
      simp [Φ, State.marginalAB_eq_marginalA, State.marginalBOfABC_eq]
