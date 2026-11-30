-- Prove2me | Theorems.hex_df.hex_6c.Thm_GroundTheory_LocalField_Padic_frobenius_zpow_apply_of_pow_eq_one
-- name    : GroundTheory.LocalField.Padic.frobenius_zpow_apply_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:12:59.521679+00:00
-- url     : https://prove2.me/theorems/df6c226b-541c-50d9-8bb8-f88f966fce06
-- title:
--   Padic: frobenius zpow apply of pow eq one
-- statement:
--   The Padic construction uses the frobenius zpow apply of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L277-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L277-L319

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
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]

theorem GroundTheory.LocalField.Padic.frobenius_zpow_apply_of_pow_eq_one {m : ℕ} (hm : m.Coprime p) (r : ℤ)
    {ξ : maximalUnramifiedExtension ℚ_[p] Ω} (hξ : ξ ^ m = 1) :
    (maximalUnramifiedExtensionFrobenius ℚ_[p] Ω ^ r) ξ =
      ξ ^ (((ZMod.unitOfCoprime p hm.symm ^ r : (ZMod m)ˣ) : ZMod m)).val := by sorry
