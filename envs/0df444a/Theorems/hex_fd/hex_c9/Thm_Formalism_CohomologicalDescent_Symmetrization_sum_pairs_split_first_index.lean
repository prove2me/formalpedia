-- Prove2me | Theorems.hex_fd.hex_c9.Thm_Formalism_CohomologicalDescent_Symmetrization_sum_pairs_split_first_index
-- name    : Formalism.CohomologicalDescent.Symmetrization.sum_pairs_split_first_index
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:10.575424+00:00
-- url     : https://prove2.me/theorems/fdc9e13a-ac91-5b5e-9e5f-95aa6350f774
-- title:
--   Symmetrization: sum pairs split first index
-- statement:
--   The Symmetrization construction uses the sum pairs split first index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L701-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L701-L708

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

theorem Formalism.CohomologicalDescent.Symmetrization.sum_pairs_split_first_index {G : Type*} [AddCommGroup G] (n : ℕ) (A : Fin (n + 1) → G)
    (B : Fin (n + 1) → Fin (n + 1) → G) :
    ∑ j, A j - ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), B j l =
      (A 0 - ∑ t : Fin n, B 0 t.succ) +
        (∑ j : Fin n, A j.succ - ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), B j.succ l.succ) := by sorry
