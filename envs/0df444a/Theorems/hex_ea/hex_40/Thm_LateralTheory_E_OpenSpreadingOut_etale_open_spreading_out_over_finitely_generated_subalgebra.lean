-- Prove2me | Theorems.hex_ea.hex_40.Thm_LateralTheory_E_OpenSpreadingOut_etale_open_spreading_out_over_finitely_generated_subalgebra
-- name    : LateralTheory.E.OpenSpreadingOut.etale_open_spreading_out_over_finitely_generated_subalgebra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:52.362574+00:00
-- url     : https://prove2.me/theorems/ea40685d-a580-5acb-b5c3-44a5c246a269
-- title:
--   Open Spreading Out: etale open spreading out over finitely generated subalgebra
-- statement:
--   The Open Spreading Out construction uses the etale open spreading out over finitely generated subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenSpreadingOut.lean#L16-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenSpreadingOut.lean#L16-L52

import Definitions.hex_2d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutLocallyQuasiFinite
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_OpenSpreadingOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut Topology
open LateralTheory LateralTheory.E LateralTheory.E.OpenSpreadingOut

theorem LateralTheory.E.OpenSpreadingOut.etale_open_spreading_out_over_finitely_generated_subalgebra : LateralTheory.E.SpreadingOutLocallyQuasiFinite.LeafOpenSpread := by sorry
