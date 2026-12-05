-- Prove2me | Theorems.hex_c4.hex_cf.Thm_Nonadditivity_ListRecovery_fraction_preimage
-- name    : Nonadditivity.ListRecovery.fraction_preimage
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:16.892117+00:00
-- url     : https://prove2.me/theorems/c4cfd16c-e46c-563b-9c3d-891672e1643f
-- title:
--   A surjective homomorphism on a uniform finite additive group is uniform
-- statement:
--   A surjective homomorphism on a uniform finite additive group is uniform.
--   The target may be an arbitrary event, including an intersection of tests.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ListRecovery.lean#L65-L86

import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/

open Nonadditivity
open Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]

theorem Nonadditivity.ListRecovery.fraction_preimage {A Y : Type*} [AddGroup A] [AddGroup Y]
    [Fintype A] [Fintype Y] [DecidableEq Y] (f : A →+ Y) (hf : Function.Surjective f)
    (E : Finset Y) :
    ((univ.filter (fun a => f a ∈ E)).card : ℝ) / Fintype.card A =
      (E.card : ℝ) / Fintype.card Y := by sorry
