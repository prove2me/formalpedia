-- Prove2me | Theorems.hex_f9.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply
-- name    : Formalism.CohomologicalDescent.Symmetrization.onModule_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:01:47.445778+00:00
-- url     : https://prove2.me/theorems/f94934ed-40d4-40e9-9863-904e4cda33d5
-- title:
--   Symmetrization: on Module apply
-- statement:
--   The Symmetrization construction uses the on Module apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L275-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L275-L276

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.onModule_apply (T : Module.End k M) (z : Tens R P M n) (g : Fin n → R × P) :
    onM k T z g = T (z g) := by sorry
