-- Prove2me | Theorems.hex_eb.hex_db.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_ideleClassRep_dvd_of_isPGroup
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd_of_isPGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:56.977487+00:00
-- url     : https://prove2.me/theorems/ebdb50ab-27e0-57ec-874d-601f80fd7b5d
-- title:
--   Prof Coh: nat Card group Cohomology two idele Class Rep dvd of is PGroup
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two idele Class Rep dvd of is PGroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelTower.lean#L194-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelTower.lean#L194-L197

import Mathlib
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd_of_isPGroup {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p Gal(L/K)) :
    Nat.card (groupCohomology (ideleClassRep K L) 2) ∣ finrank K L := by sorry
