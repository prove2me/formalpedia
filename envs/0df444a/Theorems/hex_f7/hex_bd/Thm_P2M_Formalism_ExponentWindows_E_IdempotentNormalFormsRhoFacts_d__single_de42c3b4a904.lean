-- Prove2me | Theorems.hex_f7.hex_bd.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__single_de42c3b4a904
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__single_de42c3b4a904
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:31:33.20108+00:00
-- url     : https://prove2.me/theorems/f7bdbafd-3d9e-4f9a-99ac-a5ef9d539d7c
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  single de42c3b4a904: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  single de42c3b4a904
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  single de42c3b4a904 construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts d  single de42c3b4a904 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L178-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L178-L185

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__single_de42c3b4a904 (k : ZMod n) (r : V) :
    L.dγ (Pi.single k r) = Pi.single k (L.γ k r - r) := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«dγ_single» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__single_de42c3b4a904
