-- Prove2me | Theorems.hex_f9.hex_25.Thm_Formalism_CohomologicalDescent_Symmetrization_content_toList_perm_ofFn
-- name    : Formalism.CohomologicalDescent.Symmetrization.content_toList_perm_ofFn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:03.137892+00:00
-- url     : https://prove2.me/theorems/f925cb9a-f475-5519-8749-0627b86460a9
-- title:
--   Symmetrization: content to List perm of Fn
-- statement:
--   The Symmetrization construction uses the content to List perm of Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L732-L734
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L732-L734

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.Symmetrization.content_toList_perm_ofFn {ι : Type*} {n : ℕ} (g : Fin n → ι) : (cont g).1.toList.Perm (List.ofFn g) := by sorry
