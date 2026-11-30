-- Prove2me | Theorems.hex_f7.hex_f7.Thm_PositivityTheory_TfC_OccursIff_Pair_conjDual_finite
-- name    : PositivityTheory.TfC.OccursIff.Pair.conjDual_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:40:06.714013+00:00
-- url     : https://prove2.me/theorems/f7f74dbb-6487-4535-a5ec-ddd4eb1653e4
-- title:
--   Pair: conj Dual finite
-- statement:
--   The Pair construction uses the conj Dual finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccPair.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccPair.lean#L8-L19

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_3e.hex_3f.Def_Development_WeilBound_CuspidalAdmissibility_OccPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff PositivityTheory.TfC.OccursIff.Pair

theorem PositivityTheory.TfC.OccursIff.Pair.conjDual_finite (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    FiniteDimensional ℂ (E →ₗ⋆[ℂ] ℂ) ∧ Module.finrank ℂ (E →ₗ⋆[ℂ] ℂ) ≤ Module.finrank ℂ E := by sorry
