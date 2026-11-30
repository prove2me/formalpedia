-- Prove2me | Theorems.hex_ee.hex_16.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_natDegree_shapePoly_eq
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.natDegree_shapePoly_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:16.479628+00:00
-- url     : https://prove2.me/theorems/ee162952-909a-5df5-a61d-a0069a3a2c39
-- title:
--   Binary Forms Example: nat Degree shape Poly eq
-- statement:
--   The Binary Forms Example construction uses the nat Degree shape Poly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L305-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L305-L323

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

theorem Formalism.CohomologicalDescent.BinaryFormsExample.natDegree_shapePoly_eq {p i q : ℕ} {lam2 tau : Fin q → ℕ} (h : tau ∈ shapesAll p i lam2) :
    (shapePoly lam2 tau).natDegree = i := by sorry
