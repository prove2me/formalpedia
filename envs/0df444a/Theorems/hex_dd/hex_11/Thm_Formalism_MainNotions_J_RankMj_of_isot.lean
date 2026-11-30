-- Prove2me | Theorems.hex_dd.hex_11.Thm_Formalism_MainNotions_J_RankMj_of_isot
-- name    : Formalism.MainNotions.J.RankMj_of_isot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:00:54.293339+00:00
-- url     : https://prove2.me/theorems/dd11cb28-4fdf-5e79-a2b4-5c55e60e3774
-- title:
--   J: Rank Mj of isot
-- statement:
--   The J construction uses the Rank Mj of isot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L23-L24

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.RankMj_of_isot {D : D7} (hI : Rows.IsotInternal D.what₂) (hR : Rows.IsotRank D.what₂) : RankMj D := by sorry
