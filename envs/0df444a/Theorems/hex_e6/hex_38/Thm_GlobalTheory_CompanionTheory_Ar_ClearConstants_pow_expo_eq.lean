-- Prove2me | Theorems.hex_e6.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_ClearConstants_pow_expo_eq
-- name    : GlobalTheory.CompanionTheory.Ar.ClearConstants.pow_expo_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:10:55.529335+00:00
-- url     : https://prove2.me/theorems/e6386465-b693-5c4a-a18c-99492e5c9ce4
-- title:
--   Clear Constants: pow expo eq
-- statement:
--   The Clear Constants construction uses the pow expo eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogDenominatorBoundPrimes.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogDenominatorBoundPrimes.lean#L73-L92

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClearConstants

theorem GlobalTheory.CompanionTheory.Ar.ClearConstants.pow_expo_eq {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {p q : ℕ} (hp : p.Prime) (hd : p - 1 ∣ q)
    {κ : Ω} (hκ : HT.IsCp p κ) : ∃ w ∈ W, ((p ^ expo q p : ℕ) : Ω) = w * κ ^ q := by sorry
