-- Prove2me | Definitions.hex_6f.hex_d6.Def_QIT_States_TraceNorm_Variational
-- name    : QIT_States_TraceNorm_Variational
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:01:08.539987+00:00
-- url     : https://prove2.me/theorems/6fd601c6-ca63-50c0-a31a-745ce957cfe4
-- title:
--   Trace-norm variational witness
-- statement:
--   This module proves the finite-dimensional trace-norm variational route:
--   existence of an attaining matrix unitary, the universal upper bound for every
--   matrix unitary, and the `ReferenceUnitary` squared repackaging used downstream
--   by the Uhlmann leaf.
--
--   Local source-shaped notation for the complex modulus. Mathlib's canonical API uses `‖z‖`; the source and backlog state the variational theorem with `|z|`, so this thin alias keeps the public theorem close to the source.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/TraceNorm/Variational.lean

import Definitions.hex_36.hex_ea.Def_QIT_States_Purification_PartialIsometry
import Definitions.hex_25.hex_b2.Def_QIT_States_Purification_ReferenceUnitary
import Definitions.hex_ee.hex_7f.Def_QIT_States_TraceNorm_Spectral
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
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
import Mathlib.Data.Fintype.Basic
import Definitions.hex_50.hex_f3.Def_QIT_Util_BlockMatrix

namespace QIT.LinearIsometry
end QIT.LinearIsometry

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Trace-norm variational witness

This module proves the finite-dimensional trace-norm variational route:
existence of an attaining matrix unitary, the universal upper bound for every
matrix unitary, and the `ReferenceUnitary` squared repackaging used downstream
by the Uhlmann leaf.
-/


open scoped ComplexOrder MatrixOrder

open Matrix

namespace Complex

/-- Local source-shaped notation for the complex modulus. Mathlib's canonical
API uses `‖z‖`; the source and backlog state the variational theorem with
`|z|`, so this thin alias keeps the public theorem close to the source. -/
noncomputable abbrev abs (z : ℂ) : ℝ :=
  ‖z‖

end Complex

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

























































namespace State



end State























namespace ReferenceIsometry

universe w

variable {b : Type v} [Fintype b] [DecidableEq b]






end ReferenceIsometry







end

end QIT


