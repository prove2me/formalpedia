-- Prove2me | Theorems.hex_f7.hex_a4.Thm_P2M_GlobalTheory_T_tsum_setIntegral_prod_eq_zero_of_inner__53ff8c015259
-- name    : P2M_GlobalTheory_T_tsum_setIntegral_prod_eq_zero_of_inner__53ff8c015259
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:55.915075+00:00
-- url     : https://prove2.me/theorems/f7a4994d-be15-5ba6-bf30-fcdd58987a8e
-- title:
--   P2 M Global Theory T tsum set Integral prod eq zero of inner  53ff8c015259: P2 M Global Theory T tsum set Integral prod eq zero of inner  53ff8c015259
-- statement:
--   The P2 M Global Theory T tsum set Integral prod eq zero of inner  53ff8c015259 construction uses the P2 M Global Theory T tsum set Integral prod eq zero of inner  53ff8c015259 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumSetIntegralProdEqZeroOfInnerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumSetIntegralProdEqZeroOfInnerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumSetIntegralProdEqZeroOfInner
import Mathlib
import Definitions.hex_6a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumSetIntegralProdEqZeroOfInnerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_tsum_setIntegral_prod_eq_zero_of_inner__53ff8c015259 : ∀ {G X : Type} [MeasurableSpace G], Countable X → ∀ (ν : Measure G), SFinite ν → ∀ (𝓖 : Set G) (H : X → G × G → ℂ), (∀ x, AEStronglyMeasurable (H x) (ν.prod ν)) → ∫⁻ g₁ in 𝓖, ∫⁻ g₂ in 𝓖, ∑' x, ‖H x (g₁, g₂)‖ₑ ∂ν ∂ν ≠ ⊤ → (∀ g₂, ∑' x, ∫⁻ g₁ in 𝓖, ‖H x (g₁, g₂)‖ₑ ∂ν ≠ ⊤ → ∑' x, ∫ g₁ in 𝓖, H x (g₁, g₂) ∂ν = 0) → ∑' x, ∫ p in 𝓖 ×ˢ 𝓖, H x p ∂(ν.prod ν) = 0 := by sorry

alias «GlobalTheory».«T».«tsum_setIntegral_prod_eq_zero_of_inner'» := P2M_GlobalTheory_T_tsum_setIntegral_prod_eq_zero_of_inner__53ff8c015259
