-- Prove2me | Theorems.hex_c1.hex_89.Thm_QIT_State_pureVector_marginalA_vonNeumann_eq_marginalB
-- name    : QIT.State.pureVector_marginalA_vonNeumann_eq_marginalB
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:31:08.568068+00:00
-- url     : https://prove2.me/theorems/c1892efa-7a4c-5efd-8218-6a2ef54e1c46
-- title:
--   Complementary marginals of a finite-dimensional pure bipartite state have
-- statement:
--   Complementary marginals of a finite-dimensional pure bipartite state have
--   the same von Neumann entropy.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/Entropy.lean#L551-L596

import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/















/-!
# Quantum entropy

Von Neumann entropy (spectral-sum), quantum relative entropy, conditional
entropy, and conditional mutual information. The trace norm is defined in
`QIT.States.TraceNorm.Distance`. Entropy is defined via the
eigenvalue sum (0 log 0 := 0 convention), avoiding the CFC.log eigenvalue-0
boundary. Relative entropy is exposed in bits, matching the base-2 entropy
convention used by conditional entropy and conditional mutual information.
The source definitions are registered from [Tomamichel2015FiniteResources,
renyi.tex:679-693], [Tomamichel2015FiniteResources, cond.tex:28-39], and
[SutterFawziRenner2015Recovery, universalRecMap.tex:166-169].
-/



open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

open QIT

universe u v w



variable {a : Type u} [Fintype a] [DecidableEq a]











/-! ## Order-theoretic logarithm transport

Supremum/infimum transport lemmas for `log2` and positive scaling on the
real line, consumed by the smooth-entropy endpoint characterizations. -/

section Log2OrderTransport

open Set











end Log2OrderTransport



open QIT
open QIT.State







































variable {b : Type v} [Fintype b] [DecidableEq b]







variable {c : Type w} [Fintype c] [DecidableEq c]

theorem QIT.State.pureVector_marginalA_vonNeumann_eq_marginalB
    {r : Type u} {α : Type v} [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
    (Ψ : PureVector (Prod r α)) :
    Ψ.state.marginalA.vonNeumann = Ψ.state.marginalB.vonNeumann := by sorry
