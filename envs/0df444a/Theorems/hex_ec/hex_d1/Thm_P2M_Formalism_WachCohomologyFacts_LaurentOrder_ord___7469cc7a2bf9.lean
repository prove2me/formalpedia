-- Prove2me | Theorems.hex_ec.hex_d1.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:16:51.166977+00:00
-- url     : https://prove2.me/theorems/ecd1b2cd-590b-5ded-9bd7-27d74d169561
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order ord   7469cc7a2bf9: P2 M Formalism Wach Cohomology Facts Laurent Order ord   7469cc7a2bf9
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order ord   7469cc7a2bf9 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order ord   7469cc7a2bf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L175-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L175-L175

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9 (m : ℤ) : Ord ((ℓ : ℤ) * m) (Φ P m) := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ord_Φ» := P2M_Formalism_WachCohomologyFacts_LaurentOrder_ord___7469cc7a2bf9
