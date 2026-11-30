-- Prove2me | Theorems.hex_f7.hex_9e.Thm_Formalism_MainNotions_Inhab_resChar_conj
-- name    : Formalism.MainNotions.Inhab.resChar_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:03:49.949033+00:00
-- url     : https://prove2.me/theorems/f79ebd22-08c6-54da-a0d3-a95158f55b5b
-- title:
--   Inhab: res Char conj
-- statement:
--   The Inhab construction uses the res Char conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L53-L58

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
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
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)

theorem Formalism.MainNotions.Inhab.resChar_conj (w : D.what₂.places.Pl) :
    D.what₂.places.resChar (D.what₂.places.conj w) = D.what₂.places.resChar w := by sorry
