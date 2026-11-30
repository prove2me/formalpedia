-- Prove2me | Theorems.hex_df.hex_ad.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pow_span_82f71a5a37fd
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pow_span_82f71a5a37fd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:06.104874+00:00
-- url     : https://prove2.me/theorems/dfad8021-1472-4a80-95e7-8e1e091331dc
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pow span 82f71a5a37fd: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pow span 82f71a5a37fd
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pow span 82f71a5a37fd construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pow span 82f71a5a37fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L167-L170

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pow_span_82f71a5a37fd {a : PowerSeries O} (ha : B.γ a ∈ Ideal.span {a}) (M : ℕ) :
    B.γ (a ^ M) ∈ Ideal.span {a ^ M} := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«γ_pow_span» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pow_span_82f71a5a37fd
