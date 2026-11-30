-- Prove2me | Theorems.hex_e8.hex_41.Thm_SplitDihomotopy_sph_apply
-- name    : SplitDihomotopy.sph_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:30:09.365941+00:00
-- url     : https://prove2.me/theorems/e841499a-9467-5dd1-919f-9dd42db7258a
-- title:
--   Split Dihomotopy: sph apply
-- statement:
--   The Split Dihomotopy construction uses the sph apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L137-L140
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L137-L140

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I

set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}

theorem SplitDihomotopy.sph_apply {f g : D(I, X)} (F : Dihomotopy f g) (T s t : I) :
    SecondPartHorizontallyDihomotopy F T (s, t) = F (s, ⟨_, interp_left_mem_I T t⟩) := by sorry
