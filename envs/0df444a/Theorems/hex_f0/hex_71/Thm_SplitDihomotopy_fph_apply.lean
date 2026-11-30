-- Prove2me | Theorems.hex_f0.hex_71.Thm_SplitDihomotopy_fph_apply
-- name    : SplitDihomotopy.fph_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:30:11.448752+00:00
-- url     : https://prove2.me/theorems/f0714dcb-7ce8-5b90-bf5e-2375e2d34a62
-- title:
--   Split Dihomotopy: fph apply
-- statement:
--   The Split Dihomotopy construction uses the fph apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L117-L121
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L117-L121

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}

theorem SplitDihomotopy.fph_apply {f g : D(I, X)} (F : Dihomotopy f g) (T s t : I) :
    FirstPartHorizontallyDihomotopy F T (s, t) = F (s, T * t) := by sorry
