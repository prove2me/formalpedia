-- Prove2me | Theorems.hex_f9.hex_9b.Thm_Formalism_L2_G_bsC_add_nsmul
-- name    : Formalism.L2.G.bsC_add_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:33.693146+00:00
-- url     : https://prove2.me/theorems/f99bf324-4597-5614-8d33-96cd0b419cd8
-- title:
--   G: bs C add nsmul
-- statement:
--   The G construction uses the bs C add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean#L88-L92

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G
open Formalism.FrobeniusOrbits Formalism.BasicNotions

theorem Formalism.L2.G.bsC_add_nsmul {N : ℕ} [NeZero N] (h t : ZMod N) (i : ℕ) :
    Formalism.MainNotions.Inhab.bsC h (t + i • h) = Formalism.MainNotions.Inhab.bsC h t := by sorry
