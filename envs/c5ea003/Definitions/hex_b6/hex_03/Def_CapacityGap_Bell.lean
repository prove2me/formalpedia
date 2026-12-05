-- Prove2me | Definitions.hex_b6.hex_03.Def_CapacityGap_Bell
-- name    : CapacityGap_Bell
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:27.223602+00:00
-- url     : https://prove2.me/theorems/b603579a-4c86-5c5d-ad41-e1857402020d
-- title:
--   Classical part of the Bell calculation
-- statement:
--   Classical part of the Bell calculation. The conditional noise is uniform
--   on a product of lists. The statements cover every choice of the reported lists.
--
--   Shannon entropy in nats of a mass function on a finite alphabet.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Bell.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Classical part of the Bell calculation. The conditional noise is uniform
on a product of lists. The statements cover every choice of the reported lists. -/
namespace Nonadditivity.Bell

open Finset

/-- Shannon entropy in nats of a mass function on a finite alphabet. -/
noncomputable def entropy {G : Type*} [Fintype G] (q : G → ℝ) : ℝ :=
  -∑ y, q y * Real.log (q y)

noncomputable def uniformOn {G : Type*} [DecidableEq G] (S : Finset G) (y : G) : ℝ :=
  if y ∈ S then (S.card : ℝ)⁻¹ else 0

theorem uniform_sums_one {G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : ∑ y, uniformOn S y = 1 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp [uniformOn, hn]





 def bitWeight (q : ℝ) (bit : Bool) : ℝ := if bit then q else 1-q





end Nonadditivity.Bell


