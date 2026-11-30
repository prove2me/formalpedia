-- Prove2me | Theorems.hex_e8.hex_88.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_mem_cpI
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.cp_mem_cpI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:49.661989+00:00
-- url     : https://prove2.me/theorems/e888840d-fc25-5fe9-9383-d3b32f84be11
-- title:
--   Good Places Alt: cp mem cp I
-- statement:
--   The Good Places Alt construction uses the cp mem cp I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L1234-L1235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L1234-L1235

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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.cp_mem_cpI {l : O} {m : ℕ} {f : PowerSeries O} :
    f ∈ cpI l m ↔ ∀ k, k < m → l ^ (m - k) ∣ coeff k f := by sorry
