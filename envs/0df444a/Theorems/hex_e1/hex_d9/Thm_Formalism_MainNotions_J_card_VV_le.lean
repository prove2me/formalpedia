-- Prove2me | Theorems.hex_e1.hex_d9.Thm_Formalism_MainNotions_J_card_VV_le
-- name    : Formalism.MainNotions.J.card_VV_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:28:33.1575+00:00
-- url     : https://prove2.me/theorems/e1d9eb88-6c14-546b-9e9d-e342b7af46fa
-- title:
--   J: card VV le
-- statement:
--   The J construction uses the card VV le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L185-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L185-L201

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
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

theorem Formalism.MainNotions.J.card_VV_le (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) : (product_first_zeroth_parts.VV D u w).card ≤ D.host.TT.card := by sorry
