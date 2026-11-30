-- Prove2me | Theorems.hex_e0.hex_51.Thm_SplitProperties_first_part_trans
-- name    : SplitProperties.first_part_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:50.172911+00:00
-- url     : https://prove2.me/theorems/e051ad19-9f82-57c8-81d5-9aa1f591695f
-- title:
--   Split Properties: first part trans
-- statement:
--   If `γ₁` and `γ₂` are two paths, then the first part of `γ₁.trans γ₂` split at `1/2` is `γ₁`
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L416-L421
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L416-L421

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_66.hex_c1.Thm_Dipath_trans_eval_at_half

set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
variable {x₂ : X}

theorem SplitProperties.first_part_trans (γ₁ : Dipath x₀ x₁) (γ₂ : Dipath x₁ x₂) :
    (FirstPart (γ₁.trans γ₂) (Fraction.ofPos two_pos)) =
      γ₁.cast rfl (Dipath.trans_eval_at_half γ₁ γ₂) := by sorry
