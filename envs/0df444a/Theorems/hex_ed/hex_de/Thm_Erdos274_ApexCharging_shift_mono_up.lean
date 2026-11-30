-- Prove2me | Theorems.hex_ed.hex_de.Thm_Erdos274_ApexCharging_shift_mono_up
-- name    : Erdos274.ApexCharging.shift_mono_up
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:30.91726+00:00
-- url     : https://prove2.me/theorems/eddec78a-fe3a-4b9d-a98d-d7289739e902
-- title:
--   Apex Charging: shift mono up
-- statement:
--   The Apex Charging construction uses the shift mono up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L110-L113
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L110-L113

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

theorem Erdos274.ApexCharging.shift_mono_up {H : Set (ι → ℕ)} {e e' : ι → ℕ} (h : e ≤ e') :
    shift e' (up H) ⊆ shift e (up H) := by sorry
