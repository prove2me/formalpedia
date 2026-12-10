-- Prove2me | Theorems.hex_f5.hex_eb.Thm_Formalism_L2_SG_ThmSOwn_gapRowT
-- name    : Formalism.L2.SG.ThmSOwn.gapRowT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:37:04.873409+00:00
-- url     : https://prove2.me/theorems/f5eb002f-23e7-5b30-af93-a10b118a5532
-- title:
--   Thm SOwn: gap Row T
-- statement:
--   The Thm SOwn construction uses the gap Row T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSGap.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSGap.lean#L17-L57

import Mathlib
import Definitions.hex_92.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinalP
import Definitions.hex_2c.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopRowSF
import Definitions.hex_46.hex_39.Def_Formalism_SharpRestriction_SmoothDesignExistence_FirstSectionHypothesesAtFamilyConstants
import Definitions.hex_bd.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn

theorem Formalism.L2.SG.ThmSOwn.gapRowT {𝒞 : FamClass} (hRes : Closed 𝒞 fun Fm _ => ResidEv Fm) :
    Closed (CT 𝒞) fun Fm _ => CT 𝒞 Fm → Formalism.L2.SG.LoopsTies.GapEv Fm := by sorry
