-- Prove2me | Theorems.hex_e9.hex_b3.Thm_PositivityTheory_RgHe_SM_keyId
-- name    : PositivityTheory.RgHe.SM.keyId
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:30.53595+00:00
-- url     : https://prove2.me/theorems/e9b37ec7-577f-50b9-9fc9-c70ef9d966ac
-- title:
--   SM: key Id
-- statement:
--   The SM construction uses the key Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/QminorInt.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/QminorInt.lean#L42-L56

import Definitions.hex_ed.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_RrCompCastSucc
import Definitions.hex_ce.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_QminorInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter

theorem PositivityTheory.RgHe.SM.keyId : KeyId := by sorry
