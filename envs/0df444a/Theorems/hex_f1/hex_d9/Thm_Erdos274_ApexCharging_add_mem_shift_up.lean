-- Prove2me | Theorems.hex_f1.hex_d9.Thm_Erdos274_ApexCharging_add_mem_shift_up
-- name    : Erdos274.ApexCharging.add_mem_shift_up
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:18:54.702652+00:00
-- url     : https://prove2.me/theorems/f1d9d13d-3fb5-5a27-be31-b9c2ea16e717
-- title:
--   Apex Charging: add mem shift up
-- statement:
--   A point `head + local` with `head ∈ up H` and `local ≥ e` lies in
--   `up H + e`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L105-L108
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L105-L108

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}

theorem Erdos274.ApexCharging.add_mem_shift_up {H : Set (ι → ℕ)} {hd l e : ι → ℕ} (hhd : hd ∈ up H)
    (hle : e ≤ l) : hd + l ∈ shift e (up H) := by sorry
