-- Prove2me | Definitions.hex_ee.hex_44.Def_QIT_Information_Entropy_ConditionalEntropyConcavity
-- name    : QIT_Information_Entropy_ConditionalEntropyConcavity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:09:20.786051+00:00
-- url     : https://prove2.me/theorems/ee44628b-5ec6-5d4e-b223-77a9a88b4a72
-- title:
--   Concavity of conditional entropy
-- statement:
--   This module proves the conditional-entropy concavity corollary from
--   KhatriWilde2024Principles, `Chapters/entropies.tex`, Corollary*
--   `cor-QEI:cond-entr-concave`, Eq. `eq:QEI:concavity-cond-ent`, lines 733-742.
--   The proof follows the source route: build the classical-quantum state
--   `ρ_XAB = Σ_x p_x |x⟩⟨x| ⊗ ρ^x_AB`, reindex it as an `A-X-B` tripartite state,
--   apply strong subadditivity as `I(A;X|B) ≥ 0`, and expand the two cq entropies.
--
--   The ensemble obtained by taking the `B` marginal of every bipartite member. Reassociate a source cq state `X × (A × B)` as the tripartite state `(A × X) × B` used by `I(A;X|B)`. The source cq extension, re-associated as an `A-X-B` tripartite state.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/ConditionalEntropyConcavity.lean

import Definitions.hex_29.hex_0f.Def_QIT_Information_Entropy_Holevo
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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Concavity of conditional entropy

This module proves the conditional-entropy concavity corollary from
KhatriWilde2024Principles, `Chapters/entropies.tex`, Corollary*
`cor-QEI:cond-entr-concave`, Eq. `eq:QEI:concavity-cond-ent`, lines 733-742.
The proof follows the source route: build the classical-quantum state
`ρ_XAB = Σ_x p_x |x⟩⟨x| ⊗ ρ^x_AB`, reindex it as an `A-X-B` tripartite state,
apply strong subadditivity as `I(A;X|B) ≥ 0`, and expand the two cq entropies.
-/


open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w

noncomputable section

namespace Ensemble

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

/-- The ensemble obtained by taking the `B` marginal of every bipartite member. -/
def marginalBipartiteB (E : Ensemble ι (Prod a b)) : Ensemble ι b where
  probs := E.probs
  weights_sum := E.weights_sum
  states := fun x => (E.states x).marginalB

omit [DecidableEq ι] in
@[simp]
theorem marginalBipartiteB_probs (E : Ensemble ι (Prod a b)) :
    E.marginalBipartiteB.probs = E.probs := rfl

omit [DecidableEq ι] in
@[simp]
theorem marginalBipartiteB_states (E : Ensemble ι (Prod a b)) (x : ι) :
    E.marginalBipartiteB.states x = (E.states x).marginalB := rfl



end Ensemble

namespace State

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]



/-- Reassociate a source cq state `X × (A × B)` as the tripartite state
`(A × X) × B` used by `I(A;X|B)`. -/
 def cqXABToAXBEquiv (ι : Type u) (a : Type v) (b : Type w) :
    Prod ι (Prod a b) ≃ Prod (Prod a ι) b where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun x := (x.1.2, (x.1.1, x.2))
  left_inv := by
    rintro ⟨x, a, b⟩
    rfl
  right_inv := by
    rintro ⟨⟨a, x⟩, b⟩
    rfl

/-- The source cq extension, re-associated as an `A-X-B` tripartite state. -/
 def cqAXBState (E : Ensemble ι (Prod a b)) :
    State (Prod (Prod a ι) b) :=
  E.cqState.reindex (QIT.State.cqXABToAXBEquiv ι a b)











end State

namespace Ensemble

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]

/-- The classical point mass `|x⟩⟨x|` as a density state. -/
 def classicalBasisState (x : ι) : State ι where
  matrix := Matrix.single x x (1 : ℂ)
  pos := posSemidef_single x
  trace_eq_one := by
    rw [trace_single_one, if_pos rfl]

/-- The ensemble of product states `|x⟩⟨x| ⊗ ρ_x` whose average is `E.cqState`. -/
 def cqProductEnsemble (E : Ensemble ι a) : Ensemble ι (Prod ι a) where
  probs := E.probs
  weights_sum := E.weights_sum
  states := fun x => (QIT.Ensemble.classicalBasisState x).prod (E.states x)













end Ensemble

end

end QIT


