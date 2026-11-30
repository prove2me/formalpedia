-- Prove2me | Theorems.hex_ff.hex_94.Thm_GroundTheory_ProfCoh_mappingCoconeNat_mapOfHomotopy_fst
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.mapOfHomotopy_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:55:23.942219+00:00
-- url     : https://prove2.me/theorems/ff946138-9710-45ca-9045-29fcbe476b01
-- title:
--   mapping Cocone Nat: map Of Homotopy fst
-- statement:
--   The mapping Cocone Nat construction uses the map Of Homotopy fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L75-L77

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}

theorem GroundTheory.ProfCoh.mappingCoconeNat.mapOfHomotopy_fst (h : Homotopy (f ≫ β) (α ≫ f')) :
    mapOfHomotopy h ≫ fst f' = fst f ≫ α := by sorry
