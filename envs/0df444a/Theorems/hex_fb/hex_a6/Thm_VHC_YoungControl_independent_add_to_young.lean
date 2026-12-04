-- Prove2me | Theorems.hex_fb.hex_a6.Thm_VHC_YoungControl_independent_add_to_young
-- name    : VHC.YoungControl.independent_add_to_young
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:10:47.725715+00:00
-- url     : https://prove2.me/theorems/fba6adb5-a262-55bd-b9a8-0b6f2ae93f71
-- title:
--   Independent-set member addition reduces to Young voter addition
-- statement:
--   There is a polynomial-time many-one reduction, on unary mission encodings, from making the preferred vertex a member of a maximum independent set by adding vertices to making the preferred candidate a Young winner by adding voters.
-- source:
--   Supporting construction for Theorem 10 of Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, https://arxiv.org/abs/1811.05438. The two-vertex construction works directly with addition.

import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
open VHC VHC.YoungControl

theorem VHC.YoungControl.independent_add_to_young : CookPvsNP.PolyReducible (langOf ISMemberAdd) (langOf (CCAV true YoungWinner)) := by sorry
