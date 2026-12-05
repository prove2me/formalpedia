-- Prove2me | Definitions.hex_3c.hex_a8.Def_QIT_Information_Entropy_Log2Lemmas
-- name    : QIT_Information_Entropy_Log2Lemmas
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:04:37.829184+00:00
-- url     : https://prove2.me/theorems/3ca84f35-28f9-512b-98f0-9317a8046eab
-- title:
--   Base-two logarithm scalar identities
-- statement:
--   Algebraic identities for the QIT base-two logarithm
--   `log2 x := Real.log x / Real.log 2` and the `0 log 0 := 0` convention
--   `xlog2`. The identities are consumed across the entropy, hypothesis-testing,
--   coding, and security layers; centralizing them avoids private re-proofs in
--   every consumer module.
--
--   `log₂ 1 = 0`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/Log2Lemmas.lean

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
# Base-two logarithm scalar identities

Algebraic identities for the QIT base-two logarithm
`log2 x := Real.log x / Real.log 2` and the `0 log 0 := 0` convention
`xlog2`. The identities are consumed across the entropy, hypothesis-testing,
coding, and security layers; centralizing them avoids private re-proofs in
every consumer module.
-/


namespace QIT

noncomputable section

















/-- `log₂ 1 = 0`. -/
theorem log2_one : log2 1 = 0 := by
  unfold log2
  simp



end
end QIT


