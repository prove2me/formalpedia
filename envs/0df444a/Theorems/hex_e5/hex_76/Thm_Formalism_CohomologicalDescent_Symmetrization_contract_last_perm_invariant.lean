-- Prove2me | Theorems.hex_e5.hex_76.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_perm_invariant
-- name    : Formalism.CohomologicalDescent.Symmetrization.contract_last_perm_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:38:23.644056+00:00
-- url     : https://prove2.me/theorems/e576fadd-0bcd-4a85-aa95-9524c3dc472b
-- title:
--   Symmetrization: contract last perm invariant
-- statement:
--   The Symmetrization construction uses the contract last perm invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1294-L1299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1294-L1299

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.Symmetrization.contract_last_perm_invariant {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ} (v : R × P)
    (X : Tens R P M (n + 1)) (hX : ∀ σ, perm k σ X = X) (σ : Equiv.Perm (Fin n)) :
    perm k σ (contr k (Fin.last n) v X) = contr k (Fin.last n) v X := by sorry
