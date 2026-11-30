-- Prove2me | Theorems.hex_de.hex_7f.Thm_UpperTheory_Reformulated_B_Qk67_pow_sub_mem
-- name    : UpperTheory.Reformulated.B.Qk67.pow_sub_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:57.860347+00:00
-- url     : https://prove2.me/theorems/de7fe93e-690b-4406-8770-a73b1953cccd
-- title:
--   Qk67: pow sub mem
-- statement:
--   The Qk67 construction uses the pow sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PowSubMem.lean#L3-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PowSubMem.lean#L3-L18

import Mathlib
import Definitions.hex_35.hex_d4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk67.pow_sub_mem :
    ∀ {E : Type} [inst : Field E]
    [inst_1 : NumberField E] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
    (x : NumberField.RingOfIntegers E),
    x ^ (Ideal.absNorm : Ideal (NumberField.RingOfIntegers E) → ℕ) w.asIdeal - x ∈ w.asIdeal := by sorry
