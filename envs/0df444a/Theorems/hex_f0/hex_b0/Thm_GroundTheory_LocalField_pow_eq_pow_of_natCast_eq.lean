-- Prove2me | Theorems.hex_f0.hex_b0.Thm_GroundTheory_LocalField_pow_eq_pow_of_natCast_eq
-- name    : GroundTheory.LocalField.pow_eq_pow_of_natCast_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:13:07.443792+00:00
-- url     : https://prove2.me/theorems/f0b03cfd-705b-5512-8a0f-c7869f4dd80f
-- title:
--   Local Field: pow eq pow of nat Cast eq
-- statement:
--   The Local Field construction uses the pow eq pow of nat Cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L248-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L248-L253

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup

theorem GroundTheory.LocalField.pow_eq_pow_of_natCast_eq {M : Type*} [Monoid M] {ξ : M} {m a b : ℕ} (hξ : ξ ^ m = 1)
    (h : (a : ZMod m) = b) : ξ ^ a = ξ ^ b := by sorry
