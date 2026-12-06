-- Prove2me | Theorems.hex_fe.hex_ab.Thm_GlobalTheory_T_encard_seminormBall_mul_le_convexity
-- name    : GlobalTheory.T.encard_seminormBall_mul_le_convexity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:56.626182+00:00
-- url     : https://prove2.me/theorems/feabc999-bdd8-51f4-a2d9-c108804f646e
-- title:
--   T: encard seminorm Ball mul le convexity
-- statement:
--   The T construction uses the encard seminorm Ball mul le convexity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallMulLeConvexityStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallMulLeConvexityStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallMulLeConvexity
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_61.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallMulLeConvexityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.encard_seminormBall_mul_le_convexity : ∀ (G : Type) [AddCommGroup G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → ∀ n : ℕ, 0 < n → (B n).Finite → (B n).encard * (B (n / 2)).encard ≤ (B 1).encard * (B (n ^ 2 + n / 2)).encard := by sorry
