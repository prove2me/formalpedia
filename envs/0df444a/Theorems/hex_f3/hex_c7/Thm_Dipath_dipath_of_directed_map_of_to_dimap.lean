-- Prove2me | Theorems.hex_f3.hex_c7.Thm_Dipath_dipath_of_directed_map_of_to_dimap
-- name    : Dipath.dipath_of_directed_map_of_to_dimap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:25.681455+00:00
-- url     : https://prove2.me/theorems/f3c7d0e1-9b46-5fe7-a54f-8590c9e4a336
-- title:
--   Dipath: dipath of directed map of to dimap
-- statement:
--   The Dipath construction uses the dipath of directed map of to dimap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L238-L239
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L238-L239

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

theorem Dipath.dipath_of_directed_map_of_to_dimap (γ : Dipath x y) :
  Dipath.of_directedMap (γ.toDirectedMap) = γ.cast γ.source' γ.target' := by sorry
