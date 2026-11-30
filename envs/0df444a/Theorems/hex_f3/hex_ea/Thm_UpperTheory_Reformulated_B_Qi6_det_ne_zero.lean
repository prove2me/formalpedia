-- Prove2me | Theorems.hex_f3.hex_ea.Thm_UpperTheory_Reformulated_B_Qi6_det_ne_zero
-- name    : UpperTheory.Reformulated.B.Qi6.det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:40.294875+00:00
-- url     : https://prove2.me/theorems/f3ea87f9-4e2e-565d-95c5-6411d627fcc3
-- title:
--   Qi6: det ne zero
-- statement:
--   The Qi6 construction uses the det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreTail.lean#L3-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreTail.lean#L3-L29

import Mathlib
import Definitions.hex_2a.hex_56.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi6.det_ne_zero :
    ∀ {F : Type} [inst : NormedField F] [IsUltrametricDist F] {m : ℕ}
    (t : F),
    ‖t‖ = (1 : ℝ) →
      ∀ (E : Matrix (Fin m) (Fin m) F),
        (∀ (a b : Fin m), ‖E a b‖ < (1 : ℝ)) → (t • (1 : Matrix (Fin m) (Fin m) F) + E).det ≠ (0 : F) := by sorry
