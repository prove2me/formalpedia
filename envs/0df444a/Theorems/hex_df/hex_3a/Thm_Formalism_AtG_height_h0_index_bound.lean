-- Prove2me | Theorems.hex_df.hex_3a.Thm_Formalism_AtG_height_h0_index_bound
-- name    : Formalism.AtG.height_h0_index_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:57:52.341204+00:00
-- url     : https://prove2.me/theorems/df3aae74-6a1a-494f-96a6-77c3460192ca
-- title:
--   At G: height h0 index bound
-- statement:
--   The At G construction uses the height h0 index bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/GridSquaresIndexEstimate.lean#L280-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/GridSquaresIndexEstimate.lean#L280-L288

import Definitions.hex_7b.hex_62.Def_Formalism_LocalToGlobal_ExponentGrids_ExplicitSizeInequalityIndexed
import Definitions.hex_d8.hex_f4.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_FrameHeightOfDualSlope
import Definitions.hex_0e.hex_8a.Def_Formalism_TowerValuationBounds_TowerValuationProofs_ValuationRatioIndex
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw PlOver meanLog)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef muMinDef htMap dualLat dualFrame)
noncomputable section
open Formalism Formalism.AtG

theorem Formalism.AtG.height_h0_index_bound : PassageSizeIndexed := by sorry
