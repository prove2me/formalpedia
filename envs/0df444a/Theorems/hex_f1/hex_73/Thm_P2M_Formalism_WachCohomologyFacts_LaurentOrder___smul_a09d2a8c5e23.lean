-- Prove2me | Theorems.hex_f1.hex_73.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___smul_a09d2a8c5e23
-- name    : P2M_Formalism_WachCohomologyFacts_LaurentOrder___smul_a09d2a8c5e23
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:35:37.305134+00:00
-- url     : https://prove2.me/theorems/f1736461-e526-44d3-9c34-1ea10f65bec3
-- title:
--   P2 M Formalism Wach Cohomology Facts Laurent Order   smul a09d2a8c5e23: P2 M Formalism Wach Cohomology Facts Laurent Order   smul a09d2a8c5e23
-- statement:
--   The P2 M Formalism Wach Cohomology Facts Laurent Order   smul a09d2a8c5e23 construction uses the P2 M Formalism Wach Cohomology Facts Laurent Order   smul a09d2a8c5e23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean#L115-L116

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

theorem P2M_Formalism_WachCohomologyFacts_LaurentOrder___smul_a09d2a8c5e23 (r : k) (x : LaurentSeries k) : P.ψ (r • x) = r • P.ψ x := by sorry

alias «Formalism».«WachCohomologyFacts».«LaurentOrder».«ψ_smul» := P2M_Formalism_WachCohomologyFacts_LaurentOrder___smul_a09d2a8c5e23
