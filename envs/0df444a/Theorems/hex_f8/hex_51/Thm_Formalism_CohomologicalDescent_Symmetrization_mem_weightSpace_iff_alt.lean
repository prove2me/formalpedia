-- Prove2me | Theorems.hex_f8.hex_51.Thm_Formalism_CohomologicalDescent_Symmetrization_mem_weightSpace_iff_alt
-- name    : Formalism.CohomologicalDescent.Symmetrization.mem_weightSpace_iff_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:17.518672+00:00
-- url     : https://prove2.me/theorems/f85143f7-06df-5140-ae0f-97cfbe4726d5
-- title:
--   Symmetrization: mem weight Space iff alt
-- statement:
--   The Symmetrization construction uses the mem weight Space iff alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1830-L1832
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1830-L1832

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
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]

theorem Formalism.CohomologicalDescent.Symmetrization.mem_weightSpace_iff_alt (S : HidaSetting k V P R) (κ : P ⊕ R → ℤ) (v : V) :
    v ∈ S.wt κ ↔ ∀ a, S.E a a v = (κ a : k) • v := by sorry
