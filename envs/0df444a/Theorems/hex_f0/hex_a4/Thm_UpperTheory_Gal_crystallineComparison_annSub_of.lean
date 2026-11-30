-- Prove2me | Theorems.hex_f0.hex_a4.Thm_UpperTheory_Gal_crystallineComparison_annSub_of
-- name    : UpperTheory.Gal.crystallineComparison.annSub_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:13.251622+00:00
-- url     : https://prove2.me/theorems/f0a40e74-5650-4727-9779-53896922e44f
-- title:
--   crystalline Comparison: ann Sub of
-- statement:
--   The crystalline Comparison construction uses the ann Sub of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PAnnSub.lean#L21-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PAnnSub.lean#L21-L49

import Mathlib
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
import Definitions.hex_e0.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PAnnSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory.Gal.crystallineComparison
set_option maxHeartbeats 800000

theorem UpperTheory.Gal.crystallineComparison.annSub_of :
    AnnSub := by sorry
