-- Prove2me | Theorems.hex_e4.hex_ef.Thm_Formalism_WachCohomologyFacts_LaurentOrder_level_one_iff
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.level_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:18:56.590857+00:00
-- url     : https://prove2.me/theorems/e4ef89d4-4139-4883-a7e7-8106d1acdcd1
-- title:
--   Laurent Order: level one iff
-- statement:
--   The Laurent Order construction uses the level one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L201-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L201-L216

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
variable {ℓ : ℕ} (P : PsiData k ℓ)

theorem Formalism.WachCohomologyFacts.LaurentOrder.level_one_iff (hℓ : 1 ≤ ℓ) {b m c : ℤ} (hb : b = ℓ * m + c) (h1 : 2 - (ℓ : ℤ) ≤ c) (h2 : c ≤ 1) :
    c = 1 ↔ (ℓ : ℤ) ∣ b - 1 := by sorry
