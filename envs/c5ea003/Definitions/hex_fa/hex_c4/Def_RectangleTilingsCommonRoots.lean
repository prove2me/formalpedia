-- Prove2me | Definitions.hex_fa.hex_c4.Def_RectangleTilingsCommonRoots
-- name    : RectangleTilingsCommonRoots
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:17:54.849802+00:00
-- url     : https://prove2.me/theorems/fac46758-cb11-5d05-975a-55acf38418d4
-- title:
--   RectangleTilingsCommonRoots

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Rotate
import Mathlib.Tactic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Init
import Definitions.hex_f0.hex_13.Def_RectangleTilingsCyclicReduction

/-!
# Repeated reduced words and common roots

This module keeps the primary group as Mathlib's coproduct and records the
word-level data needed to compare conjugate nonzero powers.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.CommonRoots

open Monoid.CoprodI

universe u v

/-- Repetition as a list, with the free-monoid multiplication exposed. -/
def wordPower {α : Type u} (w : List α) (n : ℕ) : List α :=
  FreeMonoid.toList (FreeMonoid.ofList w ^ n)

@[simp] theorem wordPower_zero {α : Type u} (w : List α) : wordPower w 0 = [] := rfl

@[simp] theorem wordPower_one {α : Type u} (w : List α) : wordPower w 1 = w := by
  simp [wordPower]



theorem wordPower_succ' {α : Type u} (w : List α) (n : ℕ) :
    wordPower w (n + 1) = wordPower w n ++ w := by
  simp only [wordPower, pow_succ, FreeMonoid.toList_mul, FreeMonoid.toList_ofList]





@[simp] theorem wordPower_length {α : Type u} (w : List α) (n : ℕ) :
    (wordPower w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [wordPower_succ', ih, Nat.succ_mul]















@[simp] theorem wordPower_nil {α : Type u} (n : ℕ) : wordPower ([] : List α) n = [] := by
  apply List.length_eq_zero_iff.mp
  simp















section Indexed

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]





































end Indexed

end ContinuousRectangleTilings.CommonRoots

namespace ContinuousRectangleTilings.BarFreeProduct











end ContinuousRectangleTilings.BarFreeProduct


