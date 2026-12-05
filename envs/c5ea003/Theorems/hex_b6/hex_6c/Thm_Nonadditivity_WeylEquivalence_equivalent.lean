-- Prove2me | Theorems.hex_b6.hex_6c.Thm_Nonadditivity_WeylEquivalence_equivalent
-- name    : Nonadditivity.WeylEquivalence.equivalent
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:27:50.978923+00:00
-- url     : https://prove2.me/theorems/b66c2fa4-2c7a-5192-8e0f-ee57abd6052a
-- title:
--   Agreement on a Weyl basis determines a star-algebra equivalence of
-- statement:
--   Agreement on a Weyl basis determines a star-algebra equivalence of
--   the entire physical matrix algebras.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/WeylEquivalence.lean#L15-L63

import Definitions.hex_1b.hex_01.Def_CapacityGap_WeylBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Unitary equivalence of two physical realizations with the same Weyl law. -/

open Nonadditivity
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d e : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]

theorem Nonadditivity.WeylEquivalence.equivalent (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt)
    (W : V → Matrix d d ℂ) (Y : V → Matrix e e ℂ)
    (hz : W 0 = 1) (hz' : Y 0=1)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w))
    (hm' : ∀ v w, Y v * Y w = ZMod.stdAddChar (B v w/2) • Y (v+w))
    (haW : ∀ v, W (-v)=(W v)ᴴ) (haY : ∀ v, Y (-v)=(Y v)ᴴ)
    (ht : ∀ v, (W v).trace = if v=0 then (Fintype.card d:ℂ) else 0)
    (ht' : ∀ v, (Y v).trace = if v=0 then (Fintype.card e:ℂ) else 0)
    (hd : Fintype.card V = Fintype.card d*Fintype.card d)
    (he : Fintype.card V = Fintype.card e*Fintype.card e) :
    ∃ F : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ, ∀ v, F (W v) = Y v := by sorry
