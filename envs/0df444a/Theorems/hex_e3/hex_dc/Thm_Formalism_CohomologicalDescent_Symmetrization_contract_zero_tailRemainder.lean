-- Prove2me | Theorems.hex_e3.hex_dc.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_tailRemainder
-- name    : Formalism.CohomologicalDescent.Symmetrization.contract_zero_tailRemainder
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:31:50.394714+00:00
-- url     : https://prove2.me/theorems/e3dc34e3-43b6-4726-afac-165b2662b517
-- title:
--   Symmetrization: contract zero tail Remainder
-- statement:
--   The Symmetrization construction uses the contract zero tail Remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1082-L1086
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1082-L1086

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
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.contract_zero_tailRemainder (m : ℕ) (v v0 : R × P) (z : Tens R P S.W (m + 2)) :
    contr k 0 v (tailRemainder S (m + 1) v0 z) = raisingRemainder S m v0 (contr k 0 v z) := by sorry
