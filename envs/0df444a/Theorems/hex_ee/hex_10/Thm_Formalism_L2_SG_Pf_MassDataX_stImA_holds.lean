-- Prove2me | Theorems.hex_ee.hex_10.Thm_Formalism_L2_SG_Pf_MassDataX_stImA_holds
-- name    : Formalism.L2.SG.Pf.MassDataX.stImA_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:21.11089+00:00
-- url     : https://prove2.me/theorems/ee10dc30-372a-511f-96ae-a2f69dda583f
-- title:
--   Mass Data X: st Im A holds
-- statement:
--   The Mass Data X construction uses the st Im A holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXRed.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassDataXRed.lean#L14-L16

import Definitions.hex_24.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocOpenHolds
import Definitions.hex_48.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataIndices
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets

theorem Formalism.L2.SG.Pf.MassDataX.stImA_holds {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (p : TypX X) :
    MassDataIdxSteps.StImA X hb p := by sorry
