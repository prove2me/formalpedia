-- Prove2me | Theorems.hex_e0.hex_3d.Thm_Formalism_CohomologicalDescent_Symmetrization_permFirst_commute_onModule
-- name    : Formalism.CohomologicalDescent.Symmetrization.permFirst_commute_onModule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:20.670196+00:00
-- url     : https://prove2.me/theorems/e03d4b65-8def-5270-aa0f-e1bffcc711ec
-- title:
--   Symmetrization: perm First commute on Module
-- statement:
--   The Symmetrization construction uses the perm First commute on Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L293-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L293-L295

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

theorem Formalism.CohomologicalDescent.Symmetrization.permFirst_commute_onModule (σ : Equiv.Perm (Fin n)) (T : Module.End k M) :
    Commute (permX k σ : Module.End k (Tens R P M n)) (onM k T) := by sorry
