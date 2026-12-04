-- Prove2me | Theorems.hex_ef.hex_f7.Thm_GroundTheory_ProfCoh_unramifiedLevelInv_apply
-- name    : GroundTheory.ProfCoh.unramifiedLevelInv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:12:36.617481+00:00
-- url     : https://prove2.me/theorems/eff7b760-67eb-5323-8dfe-b7b80b487c32
-- title:
--   Prof Coh: unramified Level Inv apply
-- statement:
--   The Prof Coh construction uses the unramified Level Inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantDefs.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantDefs.lean#L71-L74

import Mathlib
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
variable [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]

theorem GroundTheory.ProfCoh.unramifiedLevelInv_apply (n : ℕ+) (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2) :
    unramifiedLevelInv F Ω n y =
      unramifiedInv F (unramifiedLevel F Ω n) (h2GalUnitsAddEquiv F (unramifiedLevel F Ω n) y) := by sorry
