-- Prove2me | Theorems.hex_f8.hex_a6.Thm_GlobalTheory_InertDifferentGen_exists_mul_valuation_eq_one
-- name    : GlobalTheory.InertDifferentGen.exists_mul_valuation_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:53:55.172495+00:00
-- url     : https://prove2.me/theorems/f8a63dd6-0177-5155-84c9-b483632383bd
-- title:
--   Inert Different Gen: exists mul valuation eq one
-- statement:
--   The Inert Different Gen construction uses the exists mul valuation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseFieldGeneratorLocalDifferentInertPlace.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseFieldGeneratorLocalDifferentInertPlace.lean#L9-L27

import Mathlib
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Definitions.hex_15.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseFieldGeneratorLocalDifferentInertPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.InertDifferentGen

theorem GlobalTheory.InertDifferentGen.exists_mul_valuation_eq_one {E : Type} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (J : FractionalIdeal (𝓞 E)⁰ E) (hJ : J ≠ 0) :
    ∃ δ ∈ J⁻¹, ∃ z ∈ J, w.valuation E (δ * z) = 1 := by sorry
