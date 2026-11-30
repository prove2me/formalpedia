-- Prove2me | Theorems.hex_dc.hex_e0.Thm_GroundTheory_LocalField_charInner_artinCharacter
-- name    : GroundTheory.LocalField.charInner_artinCharacter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:11.418018+00:00
-- url     : https://prove2.me/theorems/dce0e401-05d9-58ec-9396-3971f241fdbe
-- title:
--   Local Field: char Inner artin Character
-- statement:
--   The Local Field construction uses the char Inner artin Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L135-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L135-L140

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
variable {E : Subgroup (L ≃ₐ[K] L) → Prop}
omit [IsGalois K L]

theorem GroundTheory.LocalField.charInner_artinCharacter (ψ : (L ≃ₐ[K] L) → ℂ) :
    charInner (L ≃ₐ[K] L) (fun σ ↦ (artinCharacter K L σ : ℂ)) ψ =
      charArtinConductor K L (fun σ ↦ ψ σ⁻¹) := by sorry
