-- Prove2me | Theorems.hex_fd.hex_3b.Thm_P2M_UpperTheory_Reformulated_B_SignActionTheta_sign_action_map_comm__4821f4a341e6
-- name    : P2M_UpperTheory_Reformulated_B_SignActionTheta_sign_action_map_comm__4821f4a341e6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:15:50.319778+00:00
-- url     : https://prove2.me/theorems/fd3b069d-9997-5925-a4cd-4aef037456e1
-- title:
--   P2 M Upper Theory Reformulated B Sign Action Theta sign action map comm  4821f4a341e6: P2 M Upper Theory Reformulated B Sign Action Theta sign action map comm  4821f4a341e6
-- statement:
--   The P2 M Upper Theory Reformulated B Sign Action Theta sign action map comm  4821f4a341e6 construction uses the P2 M Upper Theory Reformulated B Sign Action Theta sign action map comm  4821f4a341e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L142-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L142-L160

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

theorem P2M_UpperTheory_Reformulated_B_SignActionTheta_sign_action_map_comm__4821f4a341e6.{u_1, u_2} :
    ∀ {m : ℕ} {R : Type u_1} {S : Type u_2} [inst : CommRing R] [inst_1 : CommRing S] (f : R →+* S) (s : ℤˣ),
      (Matrix.GeneralLinearGroup.map f).comp
          (MulEquiv.toMonoidHom ((UpperTheory.Reformulated.B.SignActionTheta.sgnAct m R : ℤˣ → MulAut (GL (Fin m) R)) s)) =
        (MulEquiv.toMonoidHom
              ((UpperTheory.Reformulated.B.SignActionTheta.sgnAct m S : ℤˣ → MulAut (GL (Fin m) S)) ((MonoidHom.id ℤˣ : ℤˣ → ℤˣ) s))).comp
          (Matrix.GeneralLinearGroup.map f) := by sorry

alias «UpperTheory».«Reformulated».«B».«SignActionTheta».«sign_action_map_comm».«» := P2M_UpperTheory_Reformulated_B_SignActionTheta_sign_action_map_comm__4821f4a341e6
