-- Prove2me | Theorems.hex_e7.hex_c0.Thm_GroundTheory_LocalField_Padic_apply_of_pow_eq_one_of_coprime_of_nat
-- name    : GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_coprime_of_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:21:21.452968+00:00
-- url     : https://prove2.me/theorems/e7c0ec0e-bb63-546b-95fd-87b9d0ded61e
-- title:
--   Padic: apply of pow eq one of coprime of nat
-- statement:
--   The Padic construction uses the apply of pow eq one of coprime of nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L412-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L412-L424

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

theorem GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_coprime_of_nat (x : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (r : ℕ)
    (hx : (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ r) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : (σ : TopologicalAbelianization (Ω ≃ₐ[ℚ_[p]] Ω)) = localReciprocityLimit ℚ_[p] Ω x)
    {m : ℕ} (hm : m.Coprime p) {ζ : Ω} (hζ : ζ ^ m = 1) :
    σ ζ = ζ ^ (p ^ r) := by sorry
