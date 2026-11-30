-- Prove2me | Theorems.hex_e4.hex_70.Thm_HostParam_SlopeTestRemainingChoices_GaussRoot_ne_zero
-- name    : HostParam.SlopeTestRemainingChoices.GaussRoot.ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:35.581223+00:00
-- url     : https://prove2.me/theorems/e4701332-b3e9-5424-8167-3df69cd4044f
-- title:
--   Gauss Root: ne zero
-- statement:
--   The Gauss Root construction uses the ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/QuadraticCharacters/GaussRoot.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/QuadraticCharacters/GaussRoot.lean#L54-L60

import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_QuadraticCharacters_FieldOf
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicArithmetic_QuadraticCharacters_A0InfStabilizerTrivial
import Definitions.hex_e2.hex_5b.Def_Development_AutomorphicArithmetic_QuadraticCharacters_GaussRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
open HostParam
open HostParam.SlopeTestRemainingChoices HostParam.SlopeTestRemainingChoices.GaussRoot

theorem HostParam.SlopeTestRemainingChoices.GaussRoot.ne_zero {K : Type} [Field K] [CharZero K] {d : ℕ} (hd : d.Prime) {b : K}
    (hb : b ^ 2 = -(d : K)) : b ≠ 0 := by sorry
