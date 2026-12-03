-- Prove2me | Theorems.hex_dd.hex_ce.Thm_P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux12__8db3c277d72d
-- name    : P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux12__8db3c277d72d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T21:30:04.158284+00:00
-- url     : https://prove2.me/theorems/ddce4872-6b38-5bd9-b565-ad0b696f25ec
-- title:
--   P2 M Upper Theory Reformulated B Transpose Inverse Theta aux12  8db3c277d72d: P2 M Upper Theory Reformulated B Transpose Inverse Theta aux12  8db3c277d72d
-- statement:
--   The P2 M Upper Theory Reformulated B Transpose Inverse Theta aux12  8db3c277d72d construction uses the P2 M Upper Theory Reformulated B Transpose Inverse Theta aux12  8db3c277d72d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TransposeInverseTheta.lean#L112-L123

import Mathlib
import Definitions.hex_6f.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransposeInverseTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux12__8db3c277d72d.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.TransposeInverseTheta.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.TransposeInverseTheta.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.TransposeInverseTheta.thetaAut m R := by sorry

alias «UpperTheory».«Reformulated».«B».«TransposeInverseTheta».«aux12».«» := P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux12__8db3c277d72d
