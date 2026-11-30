-- Prove2me | Theorems.hex_dd.hex_4e.Thm_LateralTheory_Fin_LeafHens_henselization_colimit_henselian_of_henselization
-- name    : LateralTheory.Fin.LeafHens.henselization_colimit_henselian_of_henselization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:16.689159+00:00
-- url     : https://prove2.me/theorems/dd4ee3fd-5c92-513a-8986-bf80d8c9f31b
-- title:
--   Leaf Hens: henselization colimit henselian of henselization
-- statement:
--   The Leaf Hens construction uses the henselization colimit henselian of henselization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafHens.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafHens.lean#L33-L34

import Definitions.hex_de.hex_3c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCompPf
import Definitions.hex_9e.hex_42.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInvPf
import Definitions.hex_60.hex_e9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootStdPf
import Definitions.hex_9d.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootHensPf
import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
import Definitions.hex_88.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoeqPf
import Definitions.hex_f7.hex_e5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf
import Definitions.hex_fa.hex_4c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStagePf
import Definitions.hex_8b.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafColHensPf
import Definitions.hex_6a.hex_4d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafColUnivPf
import Definitions.hex_a0.hex_b7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCut
import Definitions.hex_56.hex_e2.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafHens

theorem LateralTheory.Fin.LeafHens.henselization_colimit_henselian_of_henselization : LateralTheory.CohomologicalPurity.Hz.LeafColHens := by sorry
