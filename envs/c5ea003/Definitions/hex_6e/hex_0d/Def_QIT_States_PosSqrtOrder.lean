-- Prove2me | Definitions.hex_6e.hex_0d.Def_QIT_States_PosSqrtOrder
-- name    : QIT_States_PosSqrtOrder
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:10.962035+00:00
-- url     : https://prove2.me/theorems/6e0d858e-8df5-5980-a797-3ec1c61a326f
-- title:
--   Order properties of the positive semidefinite square root
-- statement:
--   The square root is operator monotone on positive semidefinite matrices: for
--   `A ≤ B` (both Hermitian) one has `psdSqrt A ≤ psdSqrt B`. This is the
--   continuous-functional-calculus image of the scalar monotonicity of `Real.sqrt`,
--   reached through mathlib's C⋆-algebra monotonicity lemma `CFC.sqrt_le_sqrt`.
--
--   To access the C⋆-algebra-level monotonicity lemmas on a finite complex matrix we
--   register the canonical (L2-operator-norm) `NonUnitalCStarAlgebra` structure on
--   `Matrix n n ℂ`. Mathlib exposes this norm behind the `Matrix.Norms.L2Operator`
--   scope rather than committing to a single global matrix norm; we declare the
--   composite instance here so that the continuous-functional-calculus order lemmas
--   apply to `CMatrix`. The structure is sound for finite matrices: the eigenbasis
--   continuous functional calculus already registered on `Matrix` is continuous in
--   any Hausdorff topology, hence is a valid calculus for the operator-norm algebra.
--   [Wilde2011Qst, qit-notes.tex:29562-29630]
--
--   The canonical non-unital C⋆-algebra structure on a finite complex matrix, carried by the L2-operator norm. Mathlib keeps this behind the `Matrix.Norms.L2Operator` scope to avoid choosing a global matrix norm; we declare the composite instance here so that continuous-functional-calculus order lemmas (`CFC.sqrt_le_sqrt`, operator monotonicity of `CFC.rpow`) apply to `CMatrix`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/PosSqrtOrder.lean

import Definitions.hex_3e.hex_71.Def_QIT_States_PosSqrt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Order properties of the positive semidefinite square root

The square root is operator monotone on positive semidefinite matrices: for
`A ≤ B` (both Hermitian) one has `psdSqrt A ≤ psdSqrt B`. This is the
continuous-functional-calculus image of the scalar monotonicity of `Real.sqrt`,
reached through mathlib's C⋆-algebra monotonicity lemma `CFC.sqrt_le_sqrt`.

To access the C⋆-algebra-level monotonicity lemmas on a finite complex matrix we
register the canonical (L2-operator-norm) `NonUnitalCStarAlgebra` structure on
`Matrix n n ℂ`. Mathlib exposes this norm behind the `Matrix.Norms.L2Operator`
scope rather than committing to a single global matrix norm; we declare the
composite instance here so that the continuous-functional-calculus order lemmas
apply to `CMatrix`. The structure is sound for finite matrices: the eigenbasis
continuous functional calculus already registered on `Matrix` is continuous in
any Hausdorff topology, hence is a valid calculus for the operator-norm algebra.
[Wilde2011Qst, qit-notes.tex:29562-29630] -/


open scoped ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The canonical non-unital C⋆-algebra structure on a finite complex matrix,
carried by the L2-operator norm. Mathlib keeps this behind the
`Matrix.Norms.L2Operator` scope to avoid choosing a global matrix norm; we
declare the composite instance here so that continuous-functional-calculus
order lemmas (`CFC.sqrt_le_sqrt`, operator monotonicity of `CFC.rpow`) apply to
`CMatrix`. -/
noncomputable instance instCMatrixNonUnitalCStarAlgebra (n : Type u)
    [Fintype n] [DecidableEq n] : NonUnitalCStarAlgebra (Matrix n n ℂ) := ⟨⟩









end

end QIT


