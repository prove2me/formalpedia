-- Prove2me | Theorems.hex_ef.hex_33.Thm_DeletionCode_ConflictGraphWitness_edge_catalogue
-- name    : DeletionCode.ConflictGraphWitness.edge_catalogue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T06:37:48.782959+00:00
-- url     : https://prove2.me/theorems/ef33bc80-1a06-4ce8-9a43-c7df315ec92c
-- title:
--   Conflict Graph Witness: edge catalogue
-- statement:
--   Exclusion of the explicit exceptional set supplies every input to
--   separated coverage. Catalogue membership is not an edge assumption.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/ConflictGraphWitness.lean#L50-L55
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/ConflictGraphWitness.lean#L50-L55

import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Definitions.hex_d1.hex_80.Def_DeletionCode_WordGraphWitness
import Definitions.hex_e9.hex_87.Def_DeletionCode_CircleHash
import Definitions.hex_a8.hex_09.Def_DeletionCode_ConflictGraphWitness
set_option autoImplicit true
open DeletionCode DeletionCode.ConflictGraphWitness
open Windows HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph
open ConnectedBlocks AlignmentTrace WitnessCases

theorem DeletionCode.ConflictGraphWitness.edge_catalogue {t k n Q : ℕ} {H : Spectrum k →+ UnitAddCircle}
    (hcoverage : SeparatedCoverage t k n)
    {x y : Vertex (n := n) t Q H} (hxy : (graph t Q H).Adj x y) :
    CatalogueRule t k (spectrum k y.val - spectrum k x.val) := by sorry
