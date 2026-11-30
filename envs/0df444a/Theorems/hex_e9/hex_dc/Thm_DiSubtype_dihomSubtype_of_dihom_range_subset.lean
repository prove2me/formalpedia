-- Prove2me | Theorems.hex_e9.hex_dc.Thm_DiSubtype_dihomSubtype_of_dihom_range_subset
-- name    : DiSubtype.dihomSubtype_of_dihom_range_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:51.775883+00:00
-- url     : https://prove2.me/theorems/e9dc7e19-2ee8-51a2-9031-f1e7cd4d1d9e
-- title:
--   Di Subtype: dihom Subtype of dihom range subset
-- statement:
--   The Di Subtype construction uses the dihom Subtype of dihom range subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L107-L110
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L107-L110

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.dihomSubtype_of_dihom_range_subset {γ γ' : Dipath x y} (hγ : range γ ⊆ X₀) (hγ' : range γ' ⊆ X₀)
  {F : Dipath.Dihomotopy γ γ'} (hF : range F ⊆ X₀) :
    @Eq (Dipath.Dihomotopic.Quotient _ _) ⟦SubtypeDipath γ hγ⟧ ⟦SubtypeDipath γ' hγ'⟧ := by sorry
