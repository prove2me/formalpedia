-- Prove2me | Theorems.hex_db.hex_71.Thm_Formalism_WachCohomologyFacts_LaurentOrder_XS_zero
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.XS_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:19.919192+00:00
-- url     : https://prove2.me/theorems/db71b879-0a34-4986-8db9-914fd7235241
-- title:
--   Laurent Order: XS zero
-- statement:
--   The Laurent Order construction uses the XS zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L423-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L423-L424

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
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)

theorem Formalism.WachCohomologyFacts.LaurentOrder.XS_zero (b : ℤ) : XS P b (0 : Fin n → LaurentSeries k) := by sorry
