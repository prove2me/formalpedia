-- Prove2me | Theorems.hex_e3.hex_d2.Thm_Formalism_WachCohomologyFacts_LaurentOrder_XS_add
-- name    : Formalism.WachCohomologyFacts.LaurentOrder.XS_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:47:56.334995+00:00
-- url     : https://prove2.me/theorems/e3d28e50-9be4-40ff-8509-dfc75e5bae69
-- title:
--   Laurent Order: XS add
-- statement:
--   The Laurent Order construction uses the XS add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L426-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L426-L428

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

theorem Formalism.WachCohomologyFacts.LaurentOrder.XS_add {b : ℤ} {x y : Fin n → LaurentSeries k} (hx : XS P b x) (hy : XS P b y) :
    XS P b (x + y) := by sorry
