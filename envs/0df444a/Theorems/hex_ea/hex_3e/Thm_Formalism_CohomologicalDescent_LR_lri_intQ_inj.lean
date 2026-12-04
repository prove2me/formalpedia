-- Prove2me | Theorems.hex_ea.hex_3e.Thm_Formalism_CohomologicalDescent_LR_lri_intQ_inj
-- name    : Formalism.CohomologicalDescent.LR.lri_intQ_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:47:34.206824+00:00
-- url     : https://prove2.me/theorems/ea3e1a25-7ba2-5c31-8a0a-61219318ed15
-- title:
--   LR: lri int Q inj
-- statement:
--   The LR construction uses the lri int Q inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LriEVPowCoe.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LriEVPowCoe.lean#L74-L77

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem Formalism.CohomologicalDescent.LR.lri_intQ_inj (r : ℕ) : Function.Injective (intQ r r) := by sorry
