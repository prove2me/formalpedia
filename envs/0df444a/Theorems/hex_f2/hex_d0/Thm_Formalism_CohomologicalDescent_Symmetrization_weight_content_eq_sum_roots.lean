-- Prove2me | Theorems.hex_f2.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_eq_sum_roots
-- name    : Formalism.CohomologicalDescent.Symmetrization.weight_content_eq_sum_roots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:31:51.87434+00:00
-- url     : https://prove2.me/theorems/f2d03b5f-6ea4-5668-8477-b8a0dc796813
-- title:
--   Symmetrization: weight content eq sum roots
-- statement:
--   The Symmetrization construction uses the weight content eq sum roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1790-L1793
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1790-L1793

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
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.weight_content_eq_sum_roots {n : ℕ} (g : Fin n → R × P) : beta (cont g) = ∑ s, letterRoot (g s) := by sorry
