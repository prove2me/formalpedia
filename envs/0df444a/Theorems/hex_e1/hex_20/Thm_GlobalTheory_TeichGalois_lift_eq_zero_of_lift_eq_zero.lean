-- Prove2me | Theorems.hex_e1.hex_20.Thm_GlobalTheory_TeichGalois_lift_eq_zero_of_lift_eq_zero
-- name    : GlobalTheory.TeichGalois.lift_eq_zero_of_lift_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:42:04.513325+00:00
-- url     : https://prove2.me/theorems/e12087c0-e144-51dd-b9ed-cc9f6a0f5bf0
-- title:
--   Teich Galois: lift eq zero of lift eq zero
-- statement:
--   The Teich Galois construction uses the lift eq zero of lift eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FbarExistsComplexAutCompEq.lean#L71-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FbarExistsComplexAutCompEq.lean#L71-L108

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FbarExistsComplexAutCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TeichGalois
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.TeichGalois.lift_eq_zero_of_lift_eq_zero (t t' : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ht : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y)
    (ht' : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t' x = t' y → x = y)
    (f : MonoidAlgebra ℤ (Formalism.CyclotomicNorms.Fbar g)) (h : MonoidAlgebra.lift ℤ ℂ (Formalism.CyclotomicNorms.Fbar g) t' f = 0) :
    MonoidAlgebra.lift ℤ ℂ (Formalism.CyclotomicNorms.Fbar g) t f = 0 := by sorry
