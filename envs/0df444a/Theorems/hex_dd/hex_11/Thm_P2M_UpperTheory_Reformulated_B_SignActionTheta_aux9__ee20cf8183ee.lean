-- Prove2me | Theorems.hex_dd.hex_11.Thm_P2M_UpperTheory_Reformulated_B_SignActionTheta_aux9__ee20cf8183ee
-- name    : P2M_UpperTheory_Reformulated_B_SignActionTheta_aux9__ee20cf8183ee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:15:50.180177+00:00
-- url     : https://prove2.me/theorems/dd113a94-b21e-59bc-b1f4-5abd50c1c5ea
-- title:
--   P2 M Upper Theory Reformulated B Sign Action Theta aux9  ee20cf8183ee: P2 M Upper Theory Reformulated B Sign Action Theta aux9  ee20cf8183ee
-- statement:
--   The P2 M Upper Theory Reformulated B Sign Action Theta aux9  ee20cf8183ee construction uses the P2 M Upper Theory Reformulated B Sign Action Theta aux9  ee20cf8183ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L78-L86

import Mathlib
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_SignActionTheta_aux9__ee20cf8183ee.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g h : GL (Fin m) R),
      UpperTheory.Reformulated.B.SignActionTheta.theta (g * h) = UpperTheory.Reformulated.B.SignActionTheta.theta g * UpperTheory.Reformulated.B.SignActionTheta.theta h := by sorry

alias «UpperTheory».«Reformulated».«B».«SignActionTheta».«aux9».«» := P2M_UpperTheory_Reformulated_B_SignActionTheta_aux9__ee20cf8183ee
