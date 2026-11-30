-- Prove2me | Theorems.hex_e9.hex_72.Thm_Formalism_MainNotions_EmbeddingTypes_typeD_of_conj
-- name    : Formalism.MainNotions.EmbeddingTypes.typeD_of_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:39:09.944471+00:00
-- url     : https://prove2.me/theorems/e9722e02-c66b-5420-bccb-d85590c7b748
-- title:
--   Embedding Types: type D of conj
-- statement:
--   The Embedding Types construction uses the type D of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L457-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L457-L467

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain
variable {E Lc Kf : Type} [Field E] [NumberField E] [Field Lc] [Field Kf]

theorem Formalism.MainNotions.EmbeddingTypes.typeD_of_conj (sm : Set Kf) (cj : E ≃ₐ[ℚ] E) (b : E) (z : ℂ) (hz : z ≠ 0)
    (hzi : starRingEnd ℂ z = -z)
    (hcj : ∀ (φ : E →+* ℂ) (x : E), φ (cj x) = starRingEnd ℂ (φ x))
    (embK : Lc →+* Kf) (embC : Lc →+* ℂ) (u w : HeightOneSpectrum (𝓞 E))
    (h : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ w.asIdeal))
    (hU : ∀ σ : E →+* Kf, Induces sm u σ → TypeUAt b z embK embC σ)
    (σ : E →+* Kf) (hσ : Induces sm w σ) : ¬ TypeUAt b z embK embC σ := by sorry
