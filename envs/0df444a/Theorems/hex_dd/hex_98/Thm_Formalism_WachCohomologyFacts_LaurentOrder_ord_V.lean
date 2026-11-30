-- Prove2me | Theorems.hex_dd.hex_98.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_V
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.ord_V
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:24:05.587168+00:00
-- url     : https://prove2.me/theorems/dd9814f2-16bb-5042-bcf5-7da58e81e75d
-- title:
--   Laurent Order: ord V
-- statement:
--   The Laurent Order construction uses the ord V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L79-L79

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]

theorem Formalism.WachCohomologyFacts.LaurentOrder.ord_V (m : ℤ) : Ord m (V k m) := by sorry
