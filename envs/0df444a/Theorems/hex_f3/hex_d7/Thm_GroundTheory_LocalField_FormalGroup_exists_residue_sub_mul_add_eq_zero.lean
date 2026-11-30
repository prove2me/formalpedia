-- Prove2me | Theorems.hex_f3.hex_d7.Thm_GroundTheory_LocalField_FormalGroup_exists_residue_sub_mul_add_eq_zero
-- name    : GroundTheory.LocalField.FormalGroup.exists_residue_sub_mul_add_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:29.897722+00:00
-- url     : https://prove2.me/theorems/f3d75351-5b62-54fe-a0fd-f70a0edf16e5
-- title:
--   Formal Group: exists residue sub mul add eq zero
-- statement:
--   The Formal Group construction uses the exists residue sub mul add eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L86-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L86-L106

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)]
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hσ

theorem GroundTheory.LocalField.FormalGroup.exists_residue_sub_mul_add_eq_zero (v w : B) :
    ∃ z : B, residue B (σ z - v * z + w) = 0 := by sorry
