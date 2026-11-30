-- Prove2me | Theorems.hex_f6.hex_39.Thm_GlobalTheory_length_quotient_smul_sup_le
-- name    : GlobalTheory.length_quotient_smul_sup_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:39.386464+00:00
-- url     : https://prove2.me/theorems/f6393ac9-3574-4b33-bc00-a2b76b508efb
-- title:
--   Global Theory: length quotient smul sup le
-- statement:
--   The Global Theory construction uses the length quotient smul sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulSupLeIntermediate.lean#L28-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulSupLeIntermediate.lean#L28-L83

import Mathlib
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulSupLeIntermediate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
open GlobalTheory

theorem GlobalTheory.length_quotient_smul_sup_le : ∀ (O A : Type) [CommRing O] [AddCommGroup A] [Module O A]
    (Z B B' : Submodule O A) (a : O), B ≤ B' →
    Module.length O (↥Z ⧸ (Z.map (a • (LinearMap.id : A →ₗ[O] A)) ⊔ B).comap Z.subtype) ≤
      Module.length O ((↥Z ⧸ B'.comap Z.subtype) ⧸ LinearMap.range (a • (LinearMap.id :
        (↥Z ⧸ B'.comap Z.subtype) →ₗ[O] (↥Z ⧸ B'.comap Z.subtype)))) +
      Module.length O (↥(Z ⊓ B') ⧸ B.comap (Z ⊓ B').subtype) := by sorry
