-- Prove2me | Theorems.hex_ef.hex_f0.Thm_GroundTheory_LocalField_restrictAb_baseChangeArtinMap_eq_one
-- name    : GroundTheory.LocalField.restrictAb_baseChangeArtinMap_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:05.203538+00:00
-- url     : https://prove2.me/theorems/eff0bb93-e117-52ea-bf35-33fba17a5c32
-- title:
--   Local Field: restrict Ab base Change Artin Map eq one
-- statement:
--   The Local Field construction uses the restrict Ab base Change Artin Map eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L225-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean#L225-L253

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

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
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
variable {E}

theorem GroundTheory.LocalField.restrictAb_baseChangeArtinMap_eq_one {F : IntermediateField K Ω} (h : E ≤ F)
    [FiniteDimensional K F] [IsAbelianGalois E (IntermediateField.extendScalars h)] (x : Eˣ)
    (hx : x ∈ (normUnits E (IntermediateField.extendScalars h)).range) :
    restrictAb (IntermediateField.extendScalars h) (le_maximalAbelianExtension _)
      (baseChangeArtinMap K E x) = 1 := by sorry
