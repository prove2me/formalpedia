-- Prove2me | Theorems.hex_f7.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_commute_of_ne
-- name    : Formalism.CohomologicalDescent.Symmetrization.unitSecond_commute_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:31:59.823028+00:00
-- url     : https://prove2.me/theorems/f7c39666-c9b1-5bb2-bbdb-416c9130ba09
-- title:
--   Symmetrization: unit Second commute of ne
-- statement:
--   The Symmetrization construction uses the unit Second commute of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L319-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L319-L324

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
variable [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.unitSecond_commute_of_ne {i j : Fin n} (h : i ≠ j) (a b c d : R) :
    Commute (unitY k i a b : Module.End k (Tens R P M n)) (unitY k j c d) := by sorry
