-- Prove2me | Theorems.hex_df.hex_b9.Thm_Fraction_eq_zero
-- name    : Fraction.eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:27.124769+00:00
-- url     : https://prove2.me/theorems/dfb91e16-a6f0-5026-b16c-f5baff2ceec8
-- title:
--   Fraction: eq zero
-- statement:
--   For any postive `n : ℕ`, we have that `0/n = n`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L35-L38
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L35-L38

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.eq_zero {n : ℕ} (n_pos : 0 < n) : Fraction n_pos (Nat.zero_le n) = 0 := by sorry
