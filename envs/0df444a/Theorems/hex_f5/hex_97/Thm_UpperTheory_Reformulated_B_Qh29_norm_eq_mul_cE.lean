-- Prove2me | Theorems.hex_f5.hex_97.Thm_UpperTheory_Reformulated_B_Qh29_norm_eq_mul_cE
-- name    : UpperTheory.Reformulated.B.Qh29.norm_eq_mul_cE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:43.552973+00:00
-- url     : https://prove2.me/theorems/f5971f7e-7e81-57ee-89c3-436a62ec2c1a
-- title:
--   Qh29: norm eq mul c E
-- statement:
--   The Qh29 construction uses the norm eq mul c E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormEqMulCE.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormEqMulCE.lean#L7-L24

import Mathlib
import Definitions.hex_27.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormEqMulCE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh29.norm_eq_mul_cE :
    ∀ (K : Type) [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsCMField K] (y : K),
      (Algebra.algebraMap (↥(NumberField.maximalRealSubfield K)) K : ↥(NumberField.maximalRealSubfield K) → K)
          ((Algebra.norm ↥(NumberField.maximalRealSubfield K) : K → ↥(NumberField.maximalRealSubfield K)) y) =
        y * (UpperTheory.Reformulated.B.Qh29.cE K : K → K) y := by sorry
