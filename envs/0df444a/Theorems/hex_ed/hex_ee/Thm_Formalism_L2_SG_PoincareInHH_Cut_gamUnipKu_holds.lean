-- Prove2me | Theorems.hex_ed.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_gamUnipKu_holds
-- name    : Formalism.L2.SG.PoincareInHH.Cut.gamUnipKu_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:14:00.568763+00:00
-- url     : https://prove2.me/theorems/edee1814-c02b-5158-b62a-d141d0ad8b0e
-- title:
--   Cut: gam Unip Ku holds
-- statement:
--   The Cut construction uses the gam Unip Ku holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKu.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHGamUnipKu.lean#L12-L14

import Mathlib
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
import Definitions.hex_10.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
open Formalism.L2.SG.Pf.Level
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting

theorem Formalism.L2.SG.PoincareInHH.Cut.gamUnipKu_holds {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter) : GamUnipKu X u hK := by sorry
