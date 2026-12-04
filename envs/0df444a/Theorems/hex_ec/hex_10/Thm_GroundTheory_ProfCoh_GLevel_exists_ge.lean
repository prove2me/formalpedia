-- Prove2me | Theorems.hex_ec.hex_10.Thm_GroundTheory_ProfCoh_GLevel_exists_ge
-- name    : GroundTheory.ProfCoh.GLevel.exists_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:08.785689+00:00
-- url     : https://prove2.me/theorems/ec10315c-e015-5e38-bb67-c4542679211d
-- title:
--   GLevel: exists ge
-- statement:
--   The GLevel construction uses the exists ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/NormalFixingSubgroupGaloisClosure.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/NormalFixingSubgroupGaloisClosure.lean#L46-L51

import Mathlib
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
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
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
open GroundTheory.ProfCoh.GLevel
variable {K}

theorem GroundTheory.ProfCoh.GLevel.exists_ge (p q : GLevel K) : ∃ r : GLevel K, p ≤ r ∧ q ≤ r := by sorry
