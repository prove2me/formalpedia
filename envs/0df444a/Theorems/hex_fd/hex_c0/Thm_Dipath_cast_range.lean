-- Prove2me | Theorems.hex_fd.hex_c0.Thm_Dipath_cast_range
-- name    : Dipath.cast_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:04.290418+00:00
-- url     : https://prove2.me/theorems/fdc0422c-a0b7-5be7-a1d6-f43c03f1ac01
-- title:
--   Dipath: cast range
-- statement:
--   The Dipath construction uses the cast range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L232-L233
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L232-L233

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath
set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)

theorem Dipath.cast_range (γ : Dipath x y) {x' y'} (hx : x' = x) (hy : y' = y) :
  range (γ.cast hx hy) = range γ := by sorry
