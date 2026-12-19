-- Prove2me | Theorems.hex_f4.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell554V2_CertificateParts_graph_checked_0
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell554V2.CertificateParts.graph_checked_0
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T06:11:47.231986+00:00
-- url     : https://prove2.me/theorems/f4a78ec9-1309-5584-80d7-7b42f72e815b
-- title:
--   Arithmetic certificate part 1/3: Cell554V2
-- statement:
--   For the fixed rational certificate in Cell554V2, arithmetic nodes 0 through 287 all satisfy the checker when preceded by their recorded bounds. This is one contiguous component of the source certificate; it adds no hypotheses.
-- source:
--   Auxiliary finite-check subgoal derived from the pinned source certificate. Original root reference: Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointFinal/EndpointCell554V2FinalV2.lean; Git blob 2079b461d9f9c2e9416ff05a856d04bb05075cca; source SHA-256 54c499ed3bc2bfd9babddcfdd9b27032fb5374fb155caf162682b47e47c70b0f; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only. Proof-local finite-check partition into 32-node chunks under a proved Boolean append identity; original statement and every source certificate datum unchanged. This helper states the contiguous restriction to nodes [0, 288) of that exact nodes table. The final assembly retains the original root statement; no additional hypothesis is introduced.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_ff.hex_ee.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell554V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell554V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell554V2.CertificateParts.graph_checked_0 : checkFrom inputs.toList [] ((nodes.drop 0).take 288) = true := by sorry
