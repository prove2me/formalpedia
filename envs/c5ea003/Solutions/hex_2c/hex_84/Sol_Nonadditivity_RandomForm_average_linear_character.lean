-- Prove2me | solution 1 for Nonadditivity.RandomForm.average_linear_character
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:21.411186+00:00
-- url     : https://prove2.me/submissions/fba40c0c-44ee-4812-ab40-e72c1f00a327

import Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/

noncomputable section
namespace Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]









private theorem character_sum {p : ℕ} [NeZero p] {I : Type*} (s : Finset I) (f : I → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [his, AddChar.map_add_eq_mul, ih]













end Nonadditivity.RandomForm

end

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/


open Nonadditivity
open Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]

theorem solution {p : ℕ} [NeZero p] (I : Type*) [Fintype I] [DecidableEq I]
    (c : I → ZMod p) :
    (∑ J : I → ZMod p, ZMod.stdAddChar (∑ i, J i * c i)) / (Fintype.card (I → ZMod p) : ℂ) =
      if ∀ i, c i = 0 then 1 else 0 := by
  classical
  simp_rw [character_sum]
  rw [← Fintype.prod_sum (fun i (x : ZMod p) => ZMod.stdAddChar (x * c i))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  by_cases h : ∀ i, c i = 0
  · simp [h, ZMod.card]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have zeroProd : (∏ i, (if c i = 0 then (Fintype.card (ZMod p) : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    push_cast
    rw [zeroProd, zero_div, if_neg h]
