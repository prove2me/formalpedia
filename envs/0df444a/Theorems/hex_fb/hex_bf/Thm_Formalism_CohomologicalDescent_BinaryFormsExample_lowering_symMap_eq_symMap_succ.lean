-- Prove2me | Theorems.hex_fb.hex_bf.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_lowering_symMap_eq_symMap_succ
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.lowering_symMap_eq_symMap_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:28:44.762063+00:00
-- url     : https://prove2.me/theorems/fbbf45db-ccfc-5ef1-9116-8203a8758cc2
-- title:
--   Binary Forms Example: lowering sym Map eq sym Map succ
-- statement:
--   The Binary Forms Example construction uses the lowering sym Map eq sym Map succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L153-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L153-L167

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

theorem Formalism.CohomologicalDescent.BinaryFormsExample.lowering_symMap_eq_symMap_succ {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
    [Fintype P] [Fintype R] (S : HidaSetting k V P R) (n : ℕ) (v : R × P) (z : Tens R P S.W n) :
    S.f v (S.mu n z) = S.mu (n + 1) (fun g => if g 0 = v then z (Fin.tail g) else 0) := by sorry
