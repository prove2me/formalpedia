-- Prove2me | Definitions.hex_24.hex_b4.Def_QIT_States_Purification_Canonical
-- name    : QIT_States_Purification_Canonical
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:01:37.291877+00:00
-- url     : https://prove2.me/theorems/24b4b4ec-d851-505b-aaa4-97b2cec02b2c
-- title:
--   Canonical purification
-- statement:
--   The canonical purification of a density state built from its positive
--   semidefinite square root and a maximally entangled vector, following the
--   canonical square-root construction registered from [Wilde2011Qst,
--   qit-notes.tex:10238-10290] and [Gour2024Resources, BookQRT.tex:2051-2069].
--   The reference system is the first factor of `Prod a a`, traced out by
--   `partialTraceA`, matching the convention in `QIT.States.Purification.Predicate`.
--
--   The canonical purification amplitude: the maximally-entangled reshape `ψ(i,j) = (√ρ)_{j i}`, with reference index `i` and target index `j`. The rank-one kernel of the canonical amplitude traces back to the state: `partialTraceA (rankOneMatrix ψ) = ρ.matrix`. The canonical purification of `ρ`, as a pure vector on `Prod a a`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/Canonical.lean

import Definitions.hex_45.hex_cc.Def_QIT_States_MaximallyMixed
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic
import Definitions.hex_49.hex_f6.Def_QIT_States_Purification_Gram
import Definitions.hex_36.hex_ea.Def_QIT_States_Purification_PartialIsometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_1f.hex_99.Def_QIT_States_Purification_ReferenceIsometry

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Canonical purification

The canonical purification of a density state built from its positive
semidefinite square root and a maximally entangled vector, following the
canonical square-root construction registered from [Wilde2011Qst,
qit-notes.tex:10238-10290] and [Gour2024Resources, BookQRT.tex:2051-2069].
The reference system is the first factor of `Prod a a`, traced out by
`partialTraceA`, matching the convention in `QIT.States.Purification.Predicate`.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace State

/-- The canonical purification amplitude: the maximally-entangled reshape
`ψ(i,j) = (√ρ)_{j i}`, with reference index `i` and target index `j`. -/
def canonicalPurificationAmp (ρ : State a) : Prod a a → ℂ :=
  fun (i, j) => ρ.sqrtMatrix j i

/-- The rank-one kernel of the canonical amplitude traces back to the state:
`partialTraceA (rankOneMatrix ψ) = ρ.matrix`. -/
theorem canonicalPurification_matrix (ρ : State a) :
    partialTraceA (rankOneMatrix ρ.canonicalPurificationAmp) = ρ.matrix := by
  ext j j'
  simp only [partialTraceA, rankOneMatrix_apply, State.canonicalPurificationAmp]
  rw [← ρ.sqrtMatrix_mul_self, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ρ.sqrtMatrix_isHermitian.apply i j']

/-- The canonical purification of `ρ`, as a pure vector on `Prod a a`. -/
def canonicalPurification (ρ : State a) : PureVector (Prod a a) where
  amp := ρ.canonicalPurificationAmp
  trace_rankOne_eq_one := by
    rw [← partialTraceA_trace (rankOneMatrix ρ.canonicalPurificationAmp),
        canonicalPurification_matrix]
    exact ρ.trace_eq_one





end State

end

end QIT


