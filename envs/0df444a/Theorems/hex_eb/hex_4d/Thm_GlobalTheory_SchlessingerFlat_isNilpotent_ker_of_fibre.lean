-- Prove2me | Theorems.hex_eb.hex_4d.Thm_GlobalTheory_SchlessingerFlat_isNilpotent_ker_of_fibre
-- name    : GlobalTheory.SchlessingerFlat.isNilpotent_ker_of_fibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:16.366773+00:00
-- url     : https://prove2.me/theorems/eb4dc773-fa18-54ad-b4eb-0e6c96f3d9e1
-- title:
--   Schlessinger Flat: is Nilpotent ker of fibre
-- statement:
--   The Schlessinger Flat construction uses the is Nilpotent ker of fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchlessingerFlatFibreProduct.lean#L107-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchlessingerFlatFibreProduct.lean#L107-L126

import Mathlib
import Definitions.hex_29.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorInjectiveOfPowSmulEqBot
import Definitions.hex_cb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTensorInjectiveOfFlatBaseChangeKerInfStatement
import Definitions.hex_2f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatQuotientSmulTopOfSurjectiveFlatStatement
import Definitions.hex_50.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchlessingerFlatFibreProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.SchlessingerFlat

theorem GlobalTheory.SchlessingerFlat.isNilpotent_ker_of_fibre : ∀ (P R₁ R₂ R₀ : Type) [CommRing P] [CommRing R₁] [CommRing R₂] [CommRing R₀] (f₁ : P →+* R₁) (f₂ : P →+* R₂) (g₁ : R₁ →+* R₀) (g₂ : R₂ →+* R₀), g₁.comp f₁ = g₂.comp f₂ → RingHom.ker f₁ ⊓ RingHom.ker f₂ = ⊥ → IsNilpotent (RingHom.ker g₂) → IsNilpotent (RingHom.ker f₁) := by sorry
