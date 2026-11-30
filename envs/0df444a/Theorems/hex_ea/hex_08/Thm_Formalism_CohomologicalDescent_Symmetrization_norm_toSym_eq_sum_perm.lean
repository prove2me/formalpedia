-- Prove2me | Theorems.hex_ea.hex_08.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_toSym_eq_sum_perm
-- name    : Formalism.CohomologicalDescent.Symmetrization.norm_toSym_eq_sum_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:56:15.256647+00:00
-- url     : https://prove2.me/theorems/ea082bf9-2bef-4c73-9d41-dc14a4f342ee
-- title:
--   Symmetrization: norm to Sym eq sum perm
-- statement:
--   The Symmetrization construction uses the norm to Sym eq sum perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1457-L1472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1457-L1472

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.norm_toSym_eq_sum_perm (z : Tens R P M n) : NmS k (toSym k z) = ∑ σ : Equiv.Perm (Fin n), perm k σ z := by sorry
