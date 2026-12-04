-- Prove2me | Theorems.hex_f0.hex_0d.Thm_VHC_YoungControl_add_graph_reduction
-- name    : VHC.YoungControl.add_graph_reduction
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:01:22.934793+00:00
-- url     : https://prove2.me/theorems/f00df765-f32d-51c3-b589-05ec13421fc7
-- title:
--   Vertex-Cover-Member-Add reduces to Young voter addition
-- statement:
--   Vertex-Cover-Member-Add polynomial-time many-one reduces to Young voter addition in the nonunique-winner model with complete ballots. The reduction is on strings over the mission alphabet and must handle malformed input.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, arXiv:1811.05438, Theorems 9–10 and appendix pp. 20–21. Supporting construction for the Young voter-control hardness reductions.

import Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
open VHC VHC.YoungControl

theorem VHC.YoungControl.add_graph_reduction : CookPvsNP.PolyReducible (langOf VCMemberAdd) (langOf (CCAV true YoungWinner)) := by sorry
