-- Prove2me | Definitions.hex_49.hex_f6.Def_QIT_States_Purification_Gram
-- name    : QIT_States_Purification_Gram
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:20.067347+00:00
-- url     : https://prove2.me/theorems/49f6c3a3-4dc4-5664-9359-8262f1913d44
-- title:
--   Amplitude Gram matrices for purifications
-- statement:
--   This module exposes the target-side matrix view used by the purification
--   equivalence route registered from [Wilde2011Qst, qit-notes.tex:10320-10338]
--   and [Gour2024Resources, BookQRT.tex:2051-2069].  For a pure vector on
--   `Prod r a`, the reference system is the first factor.  The amplitude matrix
--   therefore has target rows and reference columns, so tracing out the reference
--   factor yields `A * Aᴴ`.
--
--   View a bipartite pure vector as a target-by-reference amplitude matrix.  The entry `Ψ.amplitudeMatrix x i` is the amplitude of reference basis vector `i` and target basis vector `x`.  With the local `rankOneMatrix` convention, the target marginal is `Ψ.amplitudeMatrix * Ψ.amplitudeMatrixᴴ`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/Gram.lean

import Definitions.hex_78.hex_17.Def_QIT_States_Purification_Predicate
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
# Amplitude Gram matrices for purifications

This module exposes the target-side matrix view used by the purification
equivalence route registered from [Wilde2011Qst, qit-notes.tex:10320-10338]
and [Gour2024Resources, BookQRT.tex:2051-2069].  For a pure vector on
`Prod r a`, the reference system is the first factor.  The amplitude matrix
therefore has target rows and reference columns, so tracing out the reference
factor yields `A * Aᴴ`.
-/


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v w

noncomputable section

namespace PureVector

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

/-- View a bipartite pure vector as a target-by-reference amplitude matrix.

The entry `Ψ.amplitudeMatrix x i` is the amplitude of reference basis vector
`i` and target basis vector `x`.  With the local `rankOneMatrix` convention,
the target marginal is `Ψ.amplitudeMatrix * Ψ.amplitudeMatrixᴴ`. -/
def amplitudeMatrix (Ψ : PureVector (Prod r a)) : Matrix a r Complex :=
  fun x i => Ψ.amp (i, x)

@[simp]
theorem amplitudeMatrix_apply (Ψ : PureVector (Prod r a)) (x : a) (i : r) :
    Ψ.amplitudeMatrix x i = Ψ.amp (i, x) :=
  rfl







end PureVector

end

end QIT


