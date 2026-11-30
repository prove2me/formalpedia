-- Prove2me | Theorems.hex_dd.hex_c9.Thm_GlobalTheory_FiltrationMultiplicative_C_mem_pow
-- name    : GlobalTheory.FiltrationMultiplicative.C_mem_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:24:47.777487+00:00
-- url     : https://prove2.me/theorems/ddc9726b-ea8f-4ae4-8f1d-8a388464efdc
-- title:
--   Filtration Multiplicative: C mem pow
-- statement:
--   The Filtration Multiplicative construction uses the C mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiltLePow.lean#L143-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiltLePow.lean#L143-L153

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiltLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.FiltrationMultiplicative
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.FiltrationMultiplicative.C_mem_pow {σ : Type} (n : ℕ) {c : O} (hc : c ∈ IsLocalRing.maximalIdeal O ^ n) :
    (C c : MvPowerSeries σ O) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ O) ^ n := by sorry
