-- Prove2me | Theorems.hex_fb.hex_eb.Thm_Nikodym_LowerBound_mem_lineIdeal
-- name    : Nikodym.LowerBound.mem_lineIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:16:09.294167+00:00
-- url     : https://prove2.me/theorems/fbeb1ebc-d61a-5645-8146-c8d0bce20ead
-- title:
--   Lower Bound: mem line Ideal
-- statement:
--   Blueprint F04: `f ∈ λ_{b,v}` iff `res_{b,v} f = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L110-L111
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L110-L111

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}

theorem Nikodym.LowerBound.mem_lineIdeal {f : MvPolynomial (Fin d) K} : f ∈ lineIdeal b v ↔ lineRes b v f = 0 := by sorry
