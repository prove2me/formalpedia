-- Prove2me | Theorems.hex_8b.hex_b4.Thm_Nonadditivity_CoreTensor_residual_nondegenerate
-- name    : Nonadditivity.CoreTensor.residual_nondegenerate
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:12:13.608329+00:00
-- url     : https://prove2.me/theorems/8bb45103-d0d6-5283-b718-337096cbcedb
-- title:
--   The ambient vector-space radical condition at a completed core implies
-- statement:
--   The ambient vector-space radical condition at a completed core implies
--   nondegeneracy on the core and on its orthogonal complement.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CoreTensor.lean#L22-L48

import Definitions.hex_a4.hex_8d.Def_CapacityGap_CoreTensor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Tensor factors on a completed core, for the same physical Weyl representation. -/

open Nonadditivity
open Nonadditivity.CoreTensor
open Finset Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

omit [DecidableEq V] in

theorem Nonadditivity.CoreTensor.residual_nondegenerate [FiniteDimensional (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (S : Submodule (ZMod p) V)
    (hcore : CoreCompletion.radical B S=⊥) :
    IsCompl S (B.orthogonal S) ∧ (B.restrict S).Nondegenerate ∧ (B.restrict (B.orthogonal S)).Nondegenerate := by sorry
