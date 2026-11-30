-- Prove2me | Theorems.hex_ef.hex_a7.Thm_ZFC_subset_iUnion
-- name    : ZFC.subset_iUnion
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T17:29:14.120806+00:00
-- url     : https://prove2.me/theorems/efa7c264-2bd9-5b99-b57a-2837d8f53b42
-- title:
--   Each member lies in the indexed union
-- statement:
--   Every member of an indexed family is contained in its union: $f\,i \subseteq \bigcup_i f\,i$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L652

import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic

universe u

variable {α : Type*} [Small.{u} α]

namespace ZFC

theorem subset_iUnion (f : α → ZFC.{u}) (i : α) : f i ⊆ ⋃ i, f i := by sorry

end ZFC
