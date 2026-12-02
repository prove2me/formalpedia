-- Prove2me | Theorems.hex_eb.hex_62.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesULiftInt_b48071c25e42
-- name    : P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesULiftInt_b48071c25e42
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:51.563394+00:00
-- url     : https://prove2.me/theorems/eb6263ce-56db-54df-adde-5cdebdfeb7b8
-- title:
--   P2 M Ground Theory Prof Coh cochain Of cocycle  cocycles ULift Int b48071c25e42: P2 M Ground Theory Prof Coh cochain Of cocycle  cocycles ULift Int b48071c25e42
-- statement:
--   The P2 M Ground Theory Prof Coh cochain Of cocycle  cocycles ULift Int b48071c25e42 construction uses the P2 M Ground Theory Prof Coh cochain Of cocycle  cocycles ULift Int b48071c25e42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolBridge.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolBridge.lean#L162-L165

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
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
open CategoryTheory Limits groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]

theorem P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesULiftInt_b48071c25e42 {n : ℕ} (z : _root_.GroundTheory.ProfCoh.cocycles A n) :
    cochainOf (uliftIntToIntRep A) (cocycleι (uliftIntToIntRep A) n (cocyclesULiftInt A z)) =
      cochainOf A (cocycleι A n z) := by sorry

alias «GroundTheory».«ProfCoh».«cochainOf_cocycleι_cocyclesULiftInt» := P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesULiftInt_b48071c25e42
