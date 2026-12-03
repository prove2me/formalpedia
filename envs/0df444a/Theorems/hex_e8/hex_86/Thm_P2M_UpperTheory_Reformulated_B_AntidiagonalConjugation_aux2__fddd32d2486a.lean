-- Prove2me | Theorems.hex_e8.hex_86.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux2__fddd32d2486a
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux2__fddd32d2486a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T21:27:34.449187+00:00
-- url     : https://prove2.me/theorems/e886bb65-ae08-5f8c-b977-1e21104b5368
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux2  fddd32d2486a: P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux2  fddd32d2486a
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux2  fddd32d2486a construction uses the P2 M Upper Theory Reformulated B Antidiagonal Conjugation aux2  fddd32d2486a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalConjugation.lean#L7-L16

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

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux2__fddd32d2486a.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.AntidiagonalConjugation.Jmat R m * UpperTheory.Reformulated.B.AntidiagonalConjugation.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalConjugation».«aux2».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux2__fddd32d2486a
