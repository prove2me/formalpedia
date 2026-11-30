-- Prove2me | Theorems.hex_fb.hex_c7.Thm_Formalism_L2_G_vOfH_add_nsmul
-- name    : Formalism.L2.G.vOfH_add_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:47:08.127584+00:00
-- url     : https://prove2.me/theorems/fbc7353c-185c-5810-a3f9-5e31b8bd675e
-- title:
--   G: v Of H add nsmul
-- statement:
--   The G construction uses the v Of H add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L83-L85

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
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
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G

theorem Formalism.L2.G.vOfH_add_nsmul (φ : Formalism.HC.Frame) (h t : φ.A) (i : ℕ) : vOfH φ h (t + i • h) = vOfH φ h t := by sorry
