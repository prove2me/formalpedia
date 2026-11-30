-- Prove2me | Theorems.hex_e6.hex_6c.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mfact_cast_ne_zero
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.mfact_cast_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:29:55.582832+00:00
-- url     : https://prove2.me/theorems/e66cbf55-e7e6-4317-940b-122bd98c252b
-- title:
--   Binary Forms Example: mfact cast ne zero
-- statement:
--   The Binary Forms Example construction uses the mfact cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L208-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L208-L211

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.BinaryFormsExample.mfact_cast_ne_zero {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] {n : ℕ} (m : Sym ι n) :
    (mfact m : k) ≠ 0 := by sorry
