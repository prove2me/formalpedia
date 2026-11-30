-- Prove2me | Theorems.hex_f2.hex_46.Thm_UpperTheory_Reformulated_B_NormLeOneOfIntegral_norm_le_one_of_int
-- name    : UpperTheory.Reformulated.B.NormLeOneOfIntegral.norm_le_one_of_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:22.999901+00:00
-- url     : https://prove2.me/theorems/f246678d-d613-5175-8b11-7ce79abe691d
-- title:
--   Norm Le One Of Integral: norm le one of int
-- statement:
--   The Norm Le One Of Integral construction uses the norm le one of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormLeOneOfIntegral.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormLeOneOfIntegral.lean#L3-L16

import Mathlib
import Definitions.hex_f3.hex_5b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.NormLeOneOfIntegral.norm_le_one_of_int :
    ∀ {A K : Type} [inst : CommRing A]
    [inst_1 : NormedField K] [IsUltrametricDist K] [inst_3 : Algebra A K],
    (∀ (a : A), ‖(Algebra.algebraMap A K : A → K) a‖ ≤ (1 : ℝ)) → ∀ {x : K}, IsIntegral A x → ‖x‖ ≤ (1 : ℝ) := by sorry
