-- Prove2me | Theorems.hex_dd.hex_48.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux5__1c0ae7ab9f89
-- name    : P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux5__1c0ae7ab9f89
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:28:19.186632+00:00
-- url     : https://prove2.me/theorems/dd48165a-f132-5e4b-a5d2-f5cf896dff81
-- title:
--   P2 M Upper Theory Reformulated B Theta Involution aux5  1c0ae7ab9f89: P2 M Upper Theory Reformulated B Theta Involution aux5  1c0ae7ab9f89
-- statement:
--   The P2 M Upper Theory Reformulated B Theta Involution aux5  1c0ae7ab9f89 construction uses the P2 M Upper Theory Reformulated B Theta Involution aux5  1c0ae7ab9f89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L33-L37

import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux5__1c0ae7ab9f89.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g : Matrix n n R).transpose * (↑g⁻¹ : Matrix n n R).transpose = (1 : Matrix n n R) := by sorry

alias «UpperTheory».«Reformulated».«B».«ThetaInvolution».«aux5».«» := P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux5__1c0ae7ab9f89
