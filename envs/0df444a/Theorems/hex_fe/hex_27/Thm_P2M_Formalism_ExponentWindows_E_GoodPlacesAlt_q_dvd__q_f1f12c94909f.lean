-- Prove2me | Theorems.hex_fe.hex_27.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_q_dvd__q_f1f12c94909f
-- name    : P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_q_dvd__q_f1f12c94909f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:31.189675+00:00
-- url     : https://prove2.me/theorems/fe27ec83-c748-518c-a4be-2e4b31ca97a7
-- title:
--   P2 M Formalism Exponent Windows E Good Places Alt q dvd  q f1f12c94909f: P2 M Formalism Exponent Windows E Good Places Alt q dvd  q f1f12c94909f
-- statement:
--   The P2 M Formalism Exponent Windows E Good Places Alt q dvd  q f1f12c94909f construction uses the P2 M Formalism Exponent Windows E Good Places Alt q dvd  q f1f12c94909f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L110-L118

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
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
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]

theorem P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_q_dvd__q_f1f12c94909f (B : Base O) (h : B.E4) : B.q ∣ B.γ B.q := by sorry

alias «Formalism».«ExponentWindows».«E».«GoodPlacesAlt».«q_dvd_γq» := P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_q_dvd__q_f1f12c94909f
