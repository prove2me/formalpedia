-- Prove2me | Definitions.hex_25.hex_b2.Def_QIT_States_Purification_ReferenceUnitary
-- name    : QIT_States_Purification_ReferenceUnitary
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:45.636255+00:00
-- url     : https://prove2.me/theorems/25b25e43-d483-5c19-a786-c4f7e015df39
-- title:
--   Reference-system unitaries and pure-vector overlaps
-- statement:
--   This module supplies the local reference-unitary and overlap API needed for the
--   Uhlmann route registered from [Wilde2011Qst, qit-notes.tex:15060-15093] and the
--   trace-norm variational source claim [Wilde2011Qst, qit-notes.tex:14119-14127].
--   It only packages the unitary action and overlap convention; it does not state
--   the trace-norm variational theorem or Uhlmann's theorem.
--
--   A unitary acting on a finite purifying reference register. A reference unitary is, in particular, a reference isometry on the same register. Apply a reference unitary to the reference side of a bipartite pure vector.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/ReferenceUnitary.lean

import Definitions.hex_1f.hex_99.Def_QIT_States_Purification_ReferenceIsometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Reference-system unitaries and pure-vector overlaps

This module supplies the local reference-unitary and overlap API needed for the
Uhlmann route registered from [Wilde2011Qst, qit-notes.tex:15060-15093] and the
trace-norm variational source claim [Wilde2011Qst, qit-notes.tex:14119-14127].
It only packages the unitary action and overlap convention; it does not state
the trace-norm variational theorem or Uhlmann's theorem.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

/-- A unitary acting on a finite purifying reference register. -/
structure ReferenceUnitary (r : Type u) [Fintype r] [DecidableEq r] where
  matrix : Matrix.unitaryGroup r Complex

namespace ReferenceUnitary

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r]

variable (U : ReferenceUnitary r)



/-- A reference unitary is, in particular, a reference isometry on the same register. -/
def toReferenceIsometry : ReferenceIsometry r r where
  matrix := U.matrix
  isometry := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U.matrix

variable [Fintype a] [DecidableEq a]

/-- Apply a reference unitary to the reference side of a bipartite pure vector. -/
def applyPureVector (Ψ : PureVector (Prod r a)) : PureVector (Prod r a) :=
  U.toReferenceIsometry.applyPureVector Ψ





end ReferenceUnitary

namespace PureVector

variable {a : Type u}
variable [Fintype a] [DecidableEq a]

/-- Bra-ket overlap of two pure vectors, using the convention `⟨Ψ|Φ⟩`. -/
def overlap (Ψ Φ : PureVector a) : ℂ :=
  ∑ i, star (Ψ.amp i) * Φ.amp i

/-- Squared magnitude of the pure-vector overlap. -/
def overlapSq (Ψ Φ : PureVector a) : ℝ :=
  Complex.normSq (Ψ.overlap Φ)







end PureVector

end

end QIT


