-- Prove2me | solution 1 for Nonadditivity.MaskIntersection.completed_mask_test
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:25.125829+00:00
-- url     : https://prove2.me/submissions/f0d9a83a-17da-45b8-8382-0f7f39039747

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
import Theorems.hex_b1.hex_be.Thm_Nonadditivity_MaskAction_conditional_coefficient
import Theorems.hex_be.hex_a8.Thm_Nonadditivity_MaskIntersection_eq_of_coefficients

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! Transfer of the one-coordinate test in Lemma S9 to the completed mask. -/
open Nonadditivity
open Nonadditivity.MaskIntersection
open Channels
open scoped Matrix

theorem solution {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v w, ((W v)ᴴ * W w).trace = if v = w then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ j, y j * v j) • W v)
    (T C : Fin m → Bool) (extendsMask : ∀ j, T j = true → C j = true)
    (i : Fin m) (outside : C i = false) (L : Matrix d d ℂ)
    (localTest : (MaskAction.conditionalChannel (Function.update T i true) U).map L = L) :
    (MaskAction.conditionalChannel C U).map L = (MaskAction.conditionalChannel T U).map L := by
  classical
  apply eq_of_coefficients W hcard horth
  intro v
  simp only [MaskAction.conditional_coefficient U W hconj]
  by_cases kept : ∀ j, v j ≠ 0 → T j = true
  · rw [if_pos kept, if_pos (fun j hj => extendsMask j (kept j hj))]
  rw [if_neg kept]
  split_ifs with inCore
  · have absent : ¬ ∀ j, v j ≠ 0 → Function.update T i true j = true := by
      intro supported
      apply kept
      intro j hj
      have distinct : j ≠ i := by
        rintro rfl
        simpa [outside] using inCore j hj
      simpa [Function.update_of_ne distinct] using supported j hj
    have coefficient := MaskAction.conditional_coefficient U W hconj
      (Function.update T i true) L v
    simpa only [localTest, if_neg absent] using coefficient
  · rfl
