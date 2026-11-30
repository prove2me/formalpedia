-- Prove2me | Theorems.hex_db.hex_fc.Thm_GroundTheory_ProfCoh_coprime_card_quotient_primaryQuotientPreimage_lowerRamificationGroup
-- name    : GroundTheory.ProfCoh.coprime_card_quotient_primaryQuotientPreimage_lowerRamificationGroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:55:39.028995+00:00
-- url     : https://prove2.me/theorems/dbfca8d3-7d1d-4687-827d-9e1480c6e4fc
-- title:
--   Prof Coh: coprime card quotient primary Quotient Preimage lower Ramification Group
-- statement:
--   The Prof Coh construction uses the coprime card quotient primary Quotient Preimage lower Ramification Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/GroupStructure.lean#L383-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/GroupStructure.lean#L383-L387

import Mathlib
import Definitions.hex_a6.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_GroupStructureDefs
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_43.hex_ac.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_GroupStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.ProfCoh.coprime_card_quotient_primaryQuotientPreimage_lowerRamificationGroup {l : ℕ}
    (hl : l.Prime) :
    (Nat.card ((L ≃ₐ[K] L) ⧸
      primaryQuotientPreimage (lowerRamificationGroup K L 0) l)).Coprime l := by sorry
