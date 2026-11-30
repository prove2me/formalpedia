-- Prove2me | Theorems.hex_ed.hex_fa.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_isTr_zero
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:33:00.891124+00:00
-- url     : https://prove2.me/theorems/edfa9902-d69a-5091-b1be-479d948b5b9e
-- title:
--   Idempotent Normal Forms Rho Facts: is Tr zero
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the is Tr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L258-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L258-L277

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
variable {L}

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_zero {c : ZMod n} {j M g sig : ℕ} {τ : V}
    (h3 : ((⇑B.φ)^[j] X) ^ M ∈ Ideal.span {B.ff j M g})
    (h6 : ∀ v ∈ sm X (L.N c), L.γ c v - v ∈ sm (X ^ M) (L.N c) →
      ∃ K : ℕ, B.lc ^ K • v ∈ sm (X ^ M) (L.N c))
    (h7 : ∀ (K : ℕ), ∀ v ∈ L.pull c j, B.lc ^ K • v ∈ sm (B.ff j M g) (L.pull c j) →
      v ∈ sm (B.ff j M g) (L.pull c j))
    (h : L.IsTr c j M g sig 0 τ) : τ ∈ sm (B.ff j M g) (L.pull c j) := by sorry
