-- Prove2me | Theorems.hex_f2.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell622V2_CertificateParts_graph_checked_0
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell622V2.CertificateParts.graph_checked_0
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T07:17:08.194657+00:00
-- url     : https://prove2.me/theorems/f293c445-fd10-5c56-b01a-87919a3d69af
-- title:
--   Arithmetic certificate part 1/3: Cell622V2
-- statement:
--   For the fixed rational certificate in Cell622V2, arithmetic nodes 0 through 383 all satisfy the checker when preceded by their recorded bounds. This is one contiguous component of the source certificate; it adds no hypotheses.
-- source:
--   Auxiliary finite-check subgoal derived from the pinned source certificate. Original root reference: Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell622V2FinalV3.lean; Git blob 9cc83f5957c296c874d58870cac3615f9a94efc5; source SHA-256 d27f3a73879995d8de26327a1c598796edcc09aa16a0e79141e94e99fbb4e4bb; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only. Proof-local finite-check partition into 32-node chunks under a proved Boolean append identity; original statement and every source certificate datum unchanged. This helper states the contiguous restriction to nodes [0, 384) of that exact nodes table. The final assembly retains the original root statement; no additional hypothesis is introduced.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_1b.hex_77.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell622V2FinalV3
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell622V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell622V2.CertificateParts.graph_checked_0 : checkFrom inputs.toList [] ((nodes.drop 0).take 384) = true := by sorry
