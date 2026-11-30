-- Prove2me | Theorems.hex_f7.hex_66.Thm_GlobalTheory_isIntegral_of_forall_padicAlgCl_norm_le_one
-- name    : GlobalTheory.isIntegral_of_forall_padicAlgCl_norm_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:34.204321+00:00
-- url     : https://prove2.me/theorems/f766aaaf-71ac-4a90-b7d9-271b4aaee71f
-- title:
--   Global Theory: is Integral of forall padic Alg Cl norm le one
-- statement:
--   The Global Theory construction uses the is Integral of forall padic Alg Cl norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityFromPadicNormBound.lean#L38-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityFromPadicNormBound.lean#L38-L88

import Mathlib
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_85.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityFromPadicNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory

theorem GlobalTheory.isIntegral_of_forall_padicAlgCl_norm_le_one :
    ∀ (M : Type) [Field M] [NumberField M] (a : M),
      (∀ (q : ℕ) [Fact q.Prime] (τ : M →+* PadicAlgCl q), ‖τ a‖ ≤ 1) → IsIntegral ℤ a := by sorry
