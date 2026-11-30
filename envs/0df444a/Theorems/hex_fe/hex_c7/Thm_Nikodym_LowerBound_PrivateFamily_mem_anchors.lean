-- Prove2me | Theorems.hex_fe.hex_c7.Thm_Nikodym_LowerBound_PrivateFamily_mem_anchors
-- name    : Nikodym.LowerBound.PrivateFamily.mem_anchors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:15:29.585767+00:00
-- url     : https://prove2.me/theorems/fec72d0d-8e5a-539c-a392-471fe0c8f56c
-- title:
--   Private Family: mem anchors
-- statement:
--   Blueprint F05: membership in `B₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L178-L179
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L178-L179

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.mem_anchors {x : Fin d → F} : x ∈ P.anchors ↔ ∃ e, P.b e = x := by sorry
