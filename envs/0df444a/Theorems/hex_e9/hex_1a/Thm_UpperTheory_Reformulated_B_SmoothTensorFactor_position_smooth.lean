-- Prove2me | Theorems.hex_e9.hex_1a.Thm_UpperTheory_Reformulated_B_SmoothTensorFactor_position_smooth
-- name    : UpperTheory.Reformulated.B.SmoothTensorFactor.position_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:54.657494+00:00
-- url     : https://prove2.me/theorems/e91a9924-bfe0-50ca-8a32-5a173f20a5fc
-- title:
--   Smooth Tensor Factor: position smooth
-- statement:
--   The Smooth Tensor Factor construction uses the position smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SmoothTensorFactor.lean#L75-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SmoothTensorFactor.lean#L75-L99

import Mathlib
import Definitions.hex_f6.hex_ef.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothTensorFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SmoothTensorFactor.position_smooth :
    ∀ {s : ℕ} {G V : Fin s → Type} [inst : (a : Fin s) → Group (G a)] [inst_1 : (a : Fin s) → AddCommGroup (V a)]
      [inst_2 : (a : Fin s) → _root_.Module ℂ (V a)] [inst_3 : (a : Fin s) → TopologicalSpace (G a)]
      [∀ (a : Fin s), IsTopologicalGroup (G a)] (σ : (a : Fin s) → Representation ℂ (G a) (V a)),
      (∀ (a : Fin s), UpperTheory.Reformulated.B.SmoothTensorFactor.IsSmooth (σ a)) →
        ∀ (a : Fin s), UpperTheory.Reformulated.B.SmoothTensorFactor.IsSmooth (UpperTheory.Reformulated.B.SmoothTensorFactor.intersection_update_fsHerm_neg_one σ a) := by sorry
