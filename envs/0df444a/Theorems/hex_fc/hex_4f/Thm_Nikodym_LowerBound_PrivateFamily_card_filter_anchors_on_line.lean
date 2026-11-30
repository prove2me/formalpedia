-- Prove2me | Theorems.hex_fc.hex_4f.Thm_Nikodym_LowerBound_PrivateFamily_card_filter_anchors_on_line
-- name    : Nikodym.LowerBound.PrivateFamily.card_filter_anchors_on_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:15:50.807139+00:00
-- url     : https://prove2.me/theorems/fc4f2a4a-e6b2-562d-a3e0-cc0e01b90b53
-- title:
--   Private Family: card filter anchors on line
-- statement:
--   Blueprint F05: each line of the family contains exactly one anchor of `B₀`, its own.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L212-L215
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L212-L215

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.card_filter_anchors_on_line (e : E)
    [DecidablePred fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e] :
    #(P.anchors.filter fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e) = 1 := by sorry
