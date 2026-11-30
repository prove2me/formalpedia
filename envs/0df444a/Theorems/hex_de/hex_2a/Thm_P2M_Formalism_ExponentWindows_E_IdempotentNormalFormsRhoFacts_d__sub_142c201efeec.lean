-- Prove2me | Theorems.hex_de.hex_2a.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:33.558052+00:00
-- url     : https://prove2.me/theorems/de2a573e-2fa9-516a-9923-d0f5e8c2d629
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub 142c201efeec: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub 142c201efeec
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub 142c201efeec construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  sub 142c201efeec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L197-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L197-L200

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec (a b : ZMod n → V) : L.dφ (a - b) = L.dφ a - L.dφ b := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«dφ_sub» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec
