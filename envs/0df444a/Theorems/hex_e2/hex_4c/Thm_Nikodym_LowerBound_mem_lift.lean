-- Prove2me | Theorems.hex_e2.hex_4c.Thm_Nikodym_LowerBound_mem_lift
-- name    : Nikodym.LowerBound.mem_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:24:32.028424+00:00
-- url     : https://prove2.me/theorems/e24c15e0-1e86-5957-a4bc-73972704bf74
-- title:
--   Lower Bound: mem lift
-- statement:
--   Blueprint H03: membership in `lift S`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L67-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L67-L68

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.mem_lift {S : Set (Fin d → ℕ)} {β : Fin (d + 1) → ℕ} : β ∈ lift S ↔ Fin.init β ∈ S := by sorry
