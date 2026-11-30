-- Prove2me | Theorems.hex_f6.hex_10.Thm_CKLaneA3X_S_JwUsUs
-- name    : CKLaneA3X.S_JwUsUs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T03:55:32.414575+00:00
-- url     : https://prove2.me/theorems/f6102454-41c1-4f58-a883-a7897fb25f2a
-- title:
--   The A3X Jw times UsUs product has its stored enclosure
-- statement:
--   The exact original conditional source theorem: assuming Good F_Jw D_Jw and Good F_UsUs D_UsUs, the stored D_JwUsUs certificate encloses F_JwUsUs. The original analytic composition and all seven kernel-decided numerical conditions are preserved unchanged.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA3X/Step028.lean#L14

import Definitions.hex_ce.hex_26.Def_A3X_numeric_core
import Definitions.hex_92.hex_5d.Def_A3X_Step026_data
import Definitions.hex_d8.hex_6b.Def_A3X_Step027_data_functions
import Definitions.hex_00.hex_7b.Def_A3X_enclosure
import Definitions.hex_9f.hex_58.Def_A3X_Step028_first_chain

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open CKLaneA3X

theorem CKLaneA3X.S_JwUsUs (G_Jw : Good F_Jw D_Jw) (G_UsUs : Good F_UsUs D_UsUs) : Good F_JwUsUs D_JwUsUs := by sorry
