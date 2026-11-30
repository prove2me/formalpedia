-- Prove2me | Theorems.hex_f7.hex_9d.Thm_ZFC_sUnion_singleton
-- name    : ZFC.sUnion_singleton
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T15:32:35.472086+00:00
-- url     : https://prove2.me/theorems/f79dc20f-77fc-5af9-b23b-5e8466f13c7a
-- title:
--   Union of a singleton
-- statement:
--   The union of the singleton $\{x\}$ is $x$ itself: $\bigcup_0 \{x\} = x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L476

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem sUnion_singleton {x : ZFC.{u}} : ⋃₀ ({x} : ZFC) = x := by sorry

end ZFC
