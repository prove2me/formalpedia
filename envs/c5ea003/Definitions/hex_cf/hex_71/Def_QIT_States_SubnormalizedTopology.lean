-- Prove2me | Definitions.hex_cf.hex_71.Def_QIT_States_SubnormalizedTopology
-- name    : QIT_States_SubnormalizedTopology
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:02:36.699013+00:00
-- url     : https://prove2.me/theorems/cf7102f5-36ff-53b6-a795-c986f130d092
-- title:
--   Topology and compactness for subnormalized states
-- statement:
--   This module equips `SubnormalizedState a` with the topology induced by its
--   density matrix and proves the finite-dimensional compactness facts needed by
--   smooth one-shot optimization arguments.
--
--   The matrix-level subnormalized-state domain. `SubnormalizedState a` carries the topology induced by its matrix field. The matrix-level subnormalized-state domain is closed.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/SubnormalizedTopology.lean

import Definitions.hex_20.hex_a6.Def_QIT_States_Subnormalized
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
# Topology and compactness for subnormalized states

This module equips `SubnormalizedState a` with the topology induced by its
density matrix and proves the finite-dimensional compactness facts needed by
smooth one-shot optimization arguments.
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v

noncomputable section

noncomputable local instance instCMatrixCStarAlgebraForSubnormalizedTopology
    (n : Type u) [Fintype n] [DecidableEq n] : CStarAlgebra (CMatrix n) := {}

namespace SubnormalizedState

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The matrix-level subnormalized-state domain. -/
def subnormalizedMatrixSet (a : Type u) [Fintype a] : Set (CMatrix a) :=
  {M | M.PosSemidef ∧ M.trace.re ≤ 1}



/-- `SubnormalizedState a` carries the topology induced by its matrix field. -/
instance instTopologicalSpace : TopologicalSpace (SubnormalizedState a) :=
  TopologicalSpace.induced SubnormalizedState.matrix inferInstance







omit [DecidableEq a] in
/-- The matrix-level subnormalized-state domain is closed. -/
theorem subnormalizedMatrixSet_isClosed :
    IsClosed (subnormalizedMatrixSet a) := by
  classical
  have hpsd : IsClosed ({M : CMatrix a | M.PosSemidef} : Set (CMatrix a)) := by
    simpa using (psdCone a).isClosed
  have htrace :
      IsClosed ({M : CMatrix a | M.trace.re ≤ 1} : Set (CMatrix a)) := by
    exact isClosed_le
      (Complex.continuous_re.comp (Continuous.matrix_trace continuous_id))
      continuous_const
  have hset :
      subnormalizedMatrixSet a =
        ({M : CMatrix a | M.PosSemidef} ∩
          {M : CMatrix a | M.trace.re ≤ 1}) := by
    ext M
    rfl
  rw [hset]
  exact hpsd.inter htrace

/-- The matrix-level subnormalized-state domain is bounded. -/
theorem subnormalizedMatrixSet_isBounded :
    Bornology.IsBounded (subnormalizedMatrixSet a) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖(1 : CMatrix a)‖, ?_⟩
  intro M hM
  rcases hM with ⟨hMpsd, hMtr⟩
  have hnorm := State.norm_le_trace_re_mul_norm_one_of_posSemidef (a := a) hMpsd
  have htrace_bound :
      M.trace.re * ‖(1 : CMatrix a)‖ ≤ 1 * ‖(1 : CMatrix a)‖ :=
    mul_le_mul_of_nonneg_right hMtr (norm_nonneg _)
  exact le_trans hnorm (by simpa using htrace_bound)

/-- The matrix-level subnormalized-state domain is compact. -/
theorem subnormalizedMatrixSet_isCompact :
    IsCompact (subnormalizedMatrixSet a) :=
  Metric.isCompact_of_isClosed_isBounded subnormalizedMatrixSet_isClosed
    subnormalizedMatrixSet_isBounded

















section psdTraceBoundedMatrix

variable {b : Type v} [Fintype b] [DecidableEq b]













end psdTraceBoundedMatrix

end SubnormalizedState

end

end QIT


