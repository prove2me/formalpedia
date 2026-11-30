-- Prove2me | Theorems.hex_e1.hex_43.Thm_UpperTheory_Reformulated_B_Qe38_upper_triangular_mul
-- name    : UpperTheory.Reformulated.B.Qe38.upper_triangular_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:42.786289+00:00
-- url     : https://prove2.me/theorems/e143a8f1-cd85-4189-a5cb-37d9f4fdda53
-- title:
--   Qe38: upper triangular mul
-- statement:
--   The Qe38 construction uses the upper triangular mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UpperTriangularMul.lean#L3-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UpperTriangularMul.lean#L3-L13

import Mathlib
import Definitions.hex_0e.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpperTriangularMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe38.upper_triangular_mul :
    ∀ {K : Type} [inst : Field K] {n : ℕ}
    (U T : Matrix (Fin n) (Fin n) K),
    (∀ (i j : Fin n), j < i → U i j = (0 : K)) →
      (∀ (i j : Fin n), j < i → T i j = (0 : K)) → ∀ (i j : Fin n), j < i → (U * T) i j = (0 : K) := by sorry
