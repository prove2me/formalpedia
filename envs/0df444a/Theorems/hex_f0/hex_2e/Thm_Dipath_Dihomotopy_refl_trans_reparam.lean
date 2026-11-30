-- Prove2me | Theorems.hex_f0.hex_2e.Thm_Dipath_Dihomotopy_refl_trans_reparam
-- name    : Dipath.Dihomotopy.refl_trans_reparam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:12.583298+00:00
-- url     : https://prove2.me/theorems/f02e2c0f-c265-5423-8919-5a0e1c4fca56
-- title:
--   Dihomotopy: refl trans reparam
-- statement:
--   The Dihomotopy construction uses the refl trans reparam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/trans_refl.lean#L112-L123
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/trans_refl.lean#L112-L123

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext

set_option autoImplicit true
open DirectedSpace DirectedMap
open scoped unitInterval
universe u v
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x₀ x₁ : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
open Path.Homotopy

theorem Dipath.Dihomotopy.refl_trans_reparam (p : Path x₀ x₁) :
    (Path.refl x₀).trans p =
      p.reparam (fun t => ⟨ReflTransReparamAux t, reflTransReparamAux_mem_I t⟩) (by continuity)
        (Subtype.ext reflTransReparamAux_zero) (Subtype.ext reflTransReparamAux_one) := by sorry
