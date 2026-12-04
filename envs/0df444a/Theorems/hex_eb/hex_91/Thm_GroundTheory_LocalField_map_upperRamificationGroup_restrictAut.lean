-- Prove2me | Theorems.hex_eb.hex_91.Thm_GroundTheory_LocalField_map_upperRamificationGroup_restrictAut
-- name    : GroundTheory.LocalField.map_upperRamificationGroup_restrictAut
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:18:58.120998+00:00
-- url     : https://prove2.me/theorems/eb915fb0-59fe-5421-aa36-7d02c3a90460
-- title:
--   Local Field: map upper Ramification Group restrict Aut
-- statement:
--   The Local Field construction uses the map upper Ramification Group restrict Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorTransport.lean#L122-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorTransport.lean#L122-L143

import Mathlib
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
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
open ValuativeRel IsDiscreteValuationRing
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
  {L M : IntermediateField K Ω} [FiniteDimensional K L] [FiniteDimensional K M] [IsGalois K L]
  [IsGalois K M]

theorem GroundTheory.LocalField.map_upperRamificationGroup_restrictAut (h : L ≤ M) (v : ℝ) :
    (upperRamificationGroup K M v).map (restrictAut h) = upperRamificationGroup K L v := by sorry
