-- Prove2me | Theorems.hex_e6.hex_3e.Thm_Formalism_MainNotions_Inhab_twOf_conj
-- name    : Formalism.MainNotions.Inhab.twOf_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:23:31.606486+00:00
-- url     : https://prove2.me/theorems/e63e9c11-4fa8-5e94-8060-826bce4b2ad5
-- title:
--   Inhab: tw Of conj
-- statement:
--   The Inhab construction uses the tw Of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraFinal.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraFinal.lean#L76-L81

import Definitions.hex_3e.hex_05.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraF
import Definitions.hex_41.hex_f2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmExtra
import Definitions.hex_5a.hex_89.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraH
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_68.hex_d7.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraFinal
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain

theorem Formalism.MainNotions.Inhab.twOf_conj {R : Ranks} (H : Host R) (sc : Scale) (w) :
    twOf H sc ((@placesOf H.E _ _ H.cmStar).conj w) = twOf H sc w := by sorry
