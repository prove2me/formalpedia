-- Prove2me | Theorems.hex_fb.hex_9f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_oSmulW
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA.oSmulW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:23.484226+00:00
-- url     : https://prove2.me/theorems/fb9fd111-17c8-5922-a5fc-2588642204b3
-- title:
--   Bwd NA: o Smul W
-- statement:
--   The Bwd NA construction uses the o Smul W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdNB.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdNB.lean#L12-L17

import Mathlib
import Definitions.hex_f1.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNA
import Definitions.hex_9f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA.oSmulW {W : Type*} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
    (o : 𝓞 E) (w : W) : o • w = (o : E) • w := by sorry
