-- Prove2me | Theorems.hex_f5.hex_5e.Thm_DiSubtype_subtype_trans
-- name    : DiSubtype.subtype_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:48.678266+00:00
-- url     : https://prove2.me/theorems/f55ec182-16ce-535c-a35e-a1f601cc5ff8
-- title:
--   Di Subtype: subtype trans
-- statement:
--   The Di Subtype construction uses the subtype trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L75-L81
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L75-L81

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.subtype_trans {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ : range (γ₁.trans γ₂) ⊆ X₀) :
    (SubtypeDipath γ₁ (subsets_of_trans_subset hγ).1).trans (SubtypeDipath γ₂ (subsets_of_trans_subset hγ).2) =
    SubtypeDipath (γ₁.trans γ₂) hγ := by sorry
