-- Prove2me | Theorems.hex_eb.hex_50.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_diag
-- name    : Formalism.CohomologicalDescent.LP.lpc_Dpart_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:31:09.223956+00:00
-- url     : https://prove2.me/theorems/eb507162-94e8-53e1-bda7-73f3ae07a294
-- title:
--   LP: lpc Dpart diag
-- statement:
--   The LP construction uses the lpc Dpart diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L134-L140

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}

theorem Formalism.CohomologicalDescent.LP.lpc_Dpart_diag (EM : R → R → Module.End K M) (j : ℕ) (a : R) (z : Tens R P M n) (g : Fin n → R × P) :
    Dpart K EM j a a z g = EM a a (z g) + (lpc_cnt j a g : K) • z g := by sorry
