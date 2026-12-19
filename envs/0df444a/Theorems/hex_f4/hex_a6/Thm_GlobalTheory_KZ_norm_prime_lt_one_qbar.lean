-- Prove2me | Theorems.hex_f4.hex_a6.Thm_GlobalTheory_KZ_norm_prime_lt_one_qbar
-- name    : GlobalTheory.KZ.norm_prime_lt_one_qbar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T16:06:14.515825+00:00
-- url     : https://prove2.me/theorems/f4a68b58-eaaa-5df5-9250-3d3a39e5fc78
-- title:
--   KZ: norm prime lt one qbar
-- statement:
--   The KZ construction uses the norm prime lt one qbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SeriesEqZeroOfValsTendstoZero.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SeriesEqZeroOfValsTendstoZero.lean#L8-L12

import Mathlib
import Definitions.hex_b7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValuesStatement
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory

theorem GlobalTheory.KZ.norm_prime_lt_one_qbar (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Qbar l)‖ < 1 := by sorry
