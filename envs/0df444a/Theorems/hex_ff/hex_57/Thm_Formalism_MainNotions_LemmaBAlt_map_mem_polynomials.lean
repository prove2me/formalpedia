-- Prove2me | Theorems.hex_ff.hex_57.Thm_Formalism_MainNotions_LemmaBAlt_map_mem_polynomials
-- name    : Formalism.MainNotions.LemmaBAlt.map_mem_polynomials
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:33.153821+00:00
-- url     : https://prove2.me/theorems/ff577f1b-7a25-5b6a-aa5a-b48407ab13a2
-- title:
--   Lemma BAlt: map mem polynomials
-- statement:
--   The Lemma BAlt construction uses the map mem polynomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L353-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L353-L357

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.LemmaBAlt.map_mem_polynomials {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {G : MvPolynomial (Fin N × Fin n) R}
    (hG : G ∈ Pol R n B) : MvPolynomial.map φ G ∈ Pol R' n B := by sorry
