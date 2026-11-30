-- Prove2me | Theorems.hex_f6.hex_56.Thm_GroundTheory_LocalField_exists_lowerRamificationGroup_jump
-- name    : GroundTheory.LocalField.exists_lowerRamificationGroup_jump
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:49.607335+00:00
-- url     : https://prove2.me/theorems/f656ffb3-693e-58d0-9671-c5e1966e6f6e
-- title:
--   Local Field: exists lower Ramification Group jump
-- statement:
--   The Local Field construction uses the exists lower Ramification Group jump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L162-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L162-L180

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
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

theorem GroundTheory.LocalField.exists_lowerRamificationGroup_jump (ψ : (L ≃ₐ[K] L) →* ℂˣ)
    (h0 : ¬ lowerRamificationGroup K L 0 ≤ ψ.ker) :
    ∃ j : ℕ, ¬ lowerRamificationGroup K L j ≤ ψ.ker ∧
      lowerRamificationGroup K L ((j : ℤ) + 1) ≤ ψ.ker := by sorry
