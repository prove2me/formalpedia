-- Prove2me | Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
-- name    : Formalism.MainNotions.FamP.Large.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:57:46.808628+00:00
-- url     : https://prove2.me/theorems/ebd95348-5496-47bc-8dcc-cb33f0406218
-- title:
--   Large: mono
-- statement:
--   The Large construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L142-L145

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.FamP.Large.mono {eps : ℝ} {Fm : FamP eps} {K K' : TransportedAlt} {CH : ℝ} (h : Fm.Large K' CH) (hK : K.le K') :
    Fm.Large K CH := by sorry
