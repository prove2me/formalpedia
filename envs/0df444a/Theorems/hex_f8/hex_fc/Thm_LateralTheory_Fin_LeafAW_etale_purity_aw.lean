-- Prove2me | Theorems.hex_f8.hex_fc.Thm_LateralTheory_Fin_LeafAW_etale_purity_aw
-- name    : LateralTheory.Fin.LeafAW.etale_purity_aw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:16.54948+00:00
-- url     : https://prove2.me/theorems/f8fcda51-3d4e-58a4-a85f-51503da6171b
-- title:
--   Leaf AW: etale purity aw
-- statement:
--   The Leaf AW construction uses the etale purity aw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafAW.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafAW.lean#L4-L5

import Definitions.hex_79.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutFin
import Definitions.hex_55.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafAW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafAW

theorem LateralTheory.Fin.LeafAW.etale_purity_aw : LateralTheory.CohomologicalPurity.LeafAW := by sorry
