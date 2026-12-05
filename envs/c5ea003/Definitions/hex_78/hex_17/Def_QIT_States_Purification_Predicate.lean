-- Prove2me | Definitions.hex_78.hex_17.Def_QIT_States_Purification_Predicate
-- name    : QIT_States_Purification_Predicate
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:01.187993+00:00
-- url     : https://prove2.me/theorems/7817e4b4-8aac-5ff1-ab65-3f0688649b59
-- title:
--   Purification predicates
-- statement:
--   This module fixes the local reference-system convention for purification work.
--   For a pure vector on `Prod r a`, the first factor `r` is the reference register
--   and the second factor `a` is the target system. A purification of a target state
--   is therefore stated by tracing out the first factor with `partialTraceA`, matching
--   the source route registered from [Wilde2011Qst, qit-notes.tex:10238-10290] and
--   [Gour2024Resources, BookQRT.tex:2051-2069]. With this product orientation,
--   `partialTraceB` traces out the target system and leaves the reference system.
--
--   A bipartite pure vector on `Prod r a` purifies a target state on `a`.  The first product factor `r` is the reference register. The predicate traces out that first factor with `partialTraceA`, leaving the target system `a`. Unfold the purification predicate to the reference-trace convention.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/Predicate.lean

import Definitions.hex_6e.hex_a3.Def_QIT_Core_Pure
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Purification predicates

This module fixes the local reference-system convention for purification work.
For a pure vector on `Prod r a`, the first factor `r` is the reference register
and the second factor `a` is the target system. A purification of a target state
is therefore stated by tracing out the first factor with `partialTraceA`, matching
the source route registered from [Wilde2011Qst, qit-notes.tex:10238-10290] and
[Gour2024Resources, BookQRT.tex:2051-2069]. With this product orientation,
`partialTraceB` traces out the target system and leaves the reference system.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

namespace PureVector

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

/-- A bipartite pure vector on `Prod r a` purifies a target state on `a`.

The first product factor `r` is the reference register. The predicate traces out
that first factor with `partialTraceA`, leaving the target system `a`. -/
def Purifies (Ψ : PureVector (Prod r a)) (ρ : State a) : Prop :=
  partialTraceA (a := r) (b := a) Ψ.state.matrix = ρ.matrix

/-- Unfold the purification predicate to the reference-trace convention. -/
@[simp]
theorem purifies_iff (Ψ : PureVector (Prod r a)) (ρ : State a) :
    Ψ.Purifies ρ ↔
      partialTraceA (a := r) (b := a) Ψ.state.matrix = ρ.matrix :=
  Iff.rfl





end PureVector

end

end QIT


