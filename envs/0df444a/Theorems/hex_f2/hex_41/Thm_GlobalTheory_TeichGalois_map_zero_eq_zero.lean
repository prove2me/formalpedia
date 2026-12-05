-- Prove2me | Theorems.hex_f2.hex_41.Thm_GlobalTheory_TeichGalois_map_zero_eq_zero
-- name    : GlobalTheory.TeichGalois.map_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:42:17.733822+00:00
-- url     : https://prove2.me/theorems/f24127eb-f5b6-5083-bf27-86b13a373a46
-- title:
--   Teich Galois: map zero eq zero
-- statement:
--   The Teich Galois construction uses the map zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FbarExistsComplexAutCompEq.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FbarExistsComplexAutCompEq.lean#L12-L27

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

theorem GlobalTheory.TeichGalois.map_zero_eq_zero (t : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ht : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y) : t 0 = 0 := by sorry
