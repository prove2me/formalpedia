-- Prove2me | Theorems.hex_f2.hex_73.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux11__68001acdc1d2
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux11__68001acdc1d2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:14.216248+00:00
-- url     : https://prove2.me/theorems/f2738e55-85c4-53be-a6b7-94629618ce4b
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Transpose aux11  68001acdc1d2: P2 M Upper Theory Reformulated B Antidiagonal Transpose aux11  68001acdc1d2
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Transpose aux11  68001acdc1d2 construction uses the P2 M Upper Theory Reformulated B Antidiagonal Transpose aux11  68001acdc1d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L124-L129

import Mathlib
import Definitions.hex_cb.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux11__68001acdc1d2.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R],
      (if (1 : ℤˣ) = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R) =
        (1 : MulAut (GL (Fin m) R)) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalTranspose».«aux11».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux11__68001acdc1d2
