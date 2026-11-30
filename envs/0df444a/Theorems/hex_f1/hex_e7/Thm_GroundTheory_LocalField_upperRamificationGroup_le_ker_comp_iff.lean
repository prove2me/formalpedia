-- Prove2me | Theorems.hex_f1.hex_e7.Thm_GroundTheory_LocalField_upperRamificationGroup_le_ker_comp_iff
-- name    : GroundTheory.LocalField.upperRamificationGroup_le_ker_comp_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:01:12.013171+00:00
-- url     : https://prove2.me/theorems/f1e739e5-6d3e-5c44-ae0d-9d417298aa47
-- title:
--   Local Field: upper Ramification Group le ker comp iff
-- statement:
--   The Local Field construction uses the upper Ramification Group le ker comp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L91-L99

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M]

theorem GroundTheory.LocalField.upperRamificationGroup_le_ker_comp_iff (r : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M))
    (hr : ∀ v, (upperRamificationGroup K L v).map r = upperRamificationGroup K M v)
    (ψ : (M ≃ₐ[K] M) →* ℂˣ) (hψ : Function.Injective ψ) (v : ℝ) :
    upperRamificationGroup K L v ≤ (ψ.comp r).ker ↔ upperRamificationGroup K M v = ⊥ := by sorry
