-- Prove2me | Theorems.hex_38.hex_07.Thm_Nonadditivity_MaskAction_maskedCharacter
-- name    : Nonadditivity.MaskAction.maskedCharacter
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:32.871475+00:00
-- url     : https://prove2.me/theorems/3807cb73-245c-5407-adf7-594d644bc86e
-- title:
--   Averaging the characters of the unreported displacements retains exactly
-- statement:
--   Averaging the characters of the unreported displacements retains exactly
--   the labels supported on the mask. This includes empty and full masks.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskAction.lean#L16-L34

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

/-! Fourier action of a uniform displacement on the coordinates omitted by a mask. -/

open Nonadditivity
open Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]

theorem Nonadditivity.MaskAction.maskedCharacter (b : Fin m → Bool) (v : Fin m → ZMod p) :
    (∑ y, ZMod.stdAddChar (∑ i, erase b y i * v i)) /
      (Fintype.card (Fin m → ZMod p) : ℂ) =
      if ∀ i, v i ≠ 0 → b i = true then 1 else 0 := by sorry
