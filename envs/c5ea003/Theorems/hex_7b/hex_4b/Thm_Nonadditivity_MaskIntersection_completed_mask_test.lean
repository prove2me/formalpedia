-- Prove2me | Theorems.hex_7b.hex_4b.Thm_Nonadditivity_MaskIntersection_completed_mask_test
-- name    : Nonadditivity.MaskIntersection.completed_mask_test
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:25.025261+00:00
-- url     : https://prove2.me/theorems/7b4b813e-194a-5eb4-a2f8-9d72580b2455
-- title:
--   Completing the mask leaves its action on a local test unchanged whenever
-- statement:
--   Completing the mask leaves its action on a local test unchanged whenever
--   the tested coordinate remains outside the completed mask.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMCoreTest.lean#L8-L40

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.MaskIntersection
end Nonadditivity.MaskIntersection

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! Transfer of the one-coordinate test in Lemma S9 to the completed mask. -/
open Nonadditivity
open Channels
open scoped Matrix

theorem Nonadditivity.MaskIntersection.completed_mask_test {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v w, ((W v)ᴴ * W w).trace = if v = w then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ j, y j * v j) • W v)
    (T C : Fin m → Bool) (extendsMask : ∀ j, T j = true → C j = true)
    (i : Fin m) (outside : C i = false) (L : Matrix d d ℂ)
    (localTest : (MaskAction.conditionalChannel (Function.update T i true) U).map L = L) :
    (MaskAction.conditionalChannel C U).map L = (MaskAction.conditionalChannel T U).map L := by sorry
