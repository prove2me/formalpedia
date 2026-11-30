-- Prove2me | Theorems.hex_e9.hex_05.Thm_Nikodym_LowerBound_degree_bot
-- name    : Nikodym.LowerBound.degree_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:01:48.777172+00:00
-- url     : https://prove2.me/theorems/e90578e8-4eb4-5f6b-9dc1-bf5af0b6f0f6
-- title:
--   Lower Bound: degree bot
-- statement:
--   Blueprint A04: `deg (0) = 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L262-L264
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L262-L264

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.degree_bot : degree (⊥ : Ideal (MvPolynomial (Fin d) K)) = 1 := by sorry
