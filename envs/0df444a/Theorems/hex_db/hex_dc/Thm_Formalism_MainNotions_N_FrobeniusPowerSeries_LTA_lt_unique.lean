-- Prove2me | Theorems.hex_db.hex_dc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTA_lt_unique
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.lt_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:33:34.54785+00:00
-- url     : https://prove2.me/theorems/dbdc80cd-27a2-4b4e-bba2-af3c41f32937
-- title:
--   LTA: lt unique
-- statement:
--   The LTA construction uses the lt unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsGLLatBasisOfIsSplitEquiv.lean#L55-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsGLLatBasisOfIsSplitEquiv.lean#L55-L115

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
open PowerSeries
variable {O : Type*} [CommRing O]
variable [IsDomain O] [CharZero O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.lt_unique (l : ℕ) [hp : Fact l.Prime]
    (φ₀ γ γ' : O⟦X⟧ →ₐ[O] O⟦X⟧) (hφ₀ : φ₀ X = (1 + X) ^ l - 1)
    (hc : ∀ f, φ₀ (γ f) = γ (φ₀ f)) (hc' : ∀ f, φ₀ (γ' f) = γ' (φ₀ f))
    (h0 : constantCoeff (γ X) = 0) (h0' : constantCoeff (γ' X) = 0)
    (h1 : coeff 1 (γ X) = coeff 1 (γ' X)) :
    γ X = γ' X := by sorry
