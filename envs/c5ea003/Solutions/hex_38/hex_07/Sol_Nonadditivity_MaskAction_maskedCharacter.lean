-- Prove2me | solution 1 for Nonadditivity.MaskAction.maskedCharacter
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:56.103577+00:00
-- url     : https://prove2.me/submissions/1e0f44c6-2a3c-489b-bfc5-a490740a9180

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_2c.hex_84.Thm_Nonadditivity_RandomForm_average_linear_character

/-! Fourier action of a uniform displacement on the coordinates omitted by a mask. -/

open Nonadditivity
open Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]

theorem solution (b : Fin m → Bool) (v : Fin m → ZMod p) :
    (∑ y, ZMod.stdAddChar (∑ i, erase b y i * v i)) /
      (Fintype.card (Fin m → ZMod p) : ℂ) =
      if ∀ i, v i ≠ 0 → b i = true then 1 else 0 := by
  have term (y : Fin m → ZMod p) (i : Fin m) :
      erase b y i * v i = y i * erase b v i := by cases hb : b i <;> simp [erase, hb]
  simp_rw [term, RandomForm.average_linear_character]
  congr 1
  apply propext
  constructor
  · intro h i hi
    specialize h i
    cases hb : b i <;> simp_all [erase]
  · intro h i
    by_cases hz : v i = 0
    · simp [erase, hz]
    · simp [erase, h i hz]
