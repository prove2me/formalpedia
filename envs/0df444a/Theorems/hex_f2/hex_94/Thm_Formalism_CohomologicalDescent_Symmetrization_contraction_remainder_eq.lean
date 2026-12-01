-- Prove2me | Theorems.hex_f2.hex_94.Thm_Formalism_CohomologicalDescent_Symmetrization_contraction_remainder_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.contraction_remainder_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:31:41.462313+00:00
-- url     : https://prove2.me/theorems/f2942faf-6b72-4130-9ad7-c13e63fdb703
-- title:
--   Symmetrization: contraction remainder eq
-- statement:
--   The Symmetrization construction uses the contraction remainder eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1005-L1030
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1005-L1030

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

theorem Formalism.CohomologicalDescent.Symmetrization.contraction_remainder_eq (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) :
    leviRemainder S n v0 z = contr k 0 v0 (S.w • z - Om k S.EW 0 z) - ∑ t : Fin n, flippedLetterTerm S n v0 z t -
      ∑ t : Fin n, contr k 0 v0 (permY k (Equiv.swap 0 t.succ) z) := by sorry
