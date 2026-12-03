-- Prove2me | Theorems.hex_e6.hex_7d.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux12__6bf3a0e6df2d
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux12__6bf3a0e6df2d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T21:27:32.545151+00:00
-- url     : https://prove2.me/theorems/e67dcdea-91ae-5d64-afe8-7085fe73381c
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux12  6bf3a0e6df2d: P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux12  6bf3a0e6df2d
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux12  6bf3a0e6df2d construction uses the P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux12  6bf3a0e6df2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L99-L109

import Mathlib
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux12__6bf3a0e6df2d.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalConjugation».«aux12».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux12__6bf3a0e6df2d
