-- Prove2me | Theorems.hex_fc.hex_28.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_glrel
-- name    : Formalism.CohomologicalDescent.LP.lpc_Dpart_glrel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:33:26.503744+00:00
-- url     : https://prove2.me/theorems/fc282dca-ce69-4396-8e0c-4f76c527909b
-- title:
--   LP: lpc Dpart glrel
-- statement:
--   The LP construction uses the lpc Dpart glrel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L99-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L99-L114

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

theorem Formalism.CohomologicalDescent.LP.lpc_Dpart_glrel {EM : R → R → Module.End K M} (h : GlRel EM) (j : ℕ) :
    GlRel (Dpart K EM j : R → R → Module.End K (Tens R P M n)) := by sorry
