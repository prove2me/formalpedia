-- Prove2me | Theorems.hex_df.hex_b7.Thm_ZFC_mem_irrefl
-- name    : ZFC.mem_irrefl
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T17:02:11.373535+00:00
-- url     : https://prove2.me/theorems/dfb7d93f-9e42-575a-8a4d-0cd3e8631c7a
-- title:
--   No set is a member of itself
-- statement:
--   No ZFC set is a member of itself: $x \notin x$ (irreflexivity of $\in$, a consequence of well-foundedness).
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L568

import Definitions.hex_67.hex_81.Def_ZFC_core

universe u

namespace ZFC

theorem mem_irrefl (x : ZFC) : x ∉ x := by sorry

end ZFC
