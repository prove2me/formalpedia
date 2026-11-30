-- Prove2me | Theorems.hex_e4.hex_95.Thm_GroundTheory_ProfCoh_homologyMap_piMap_piHomologyIso_hom
-- name    : GroundTheory.ProfCoh.homologyMap_piMap_piHomologyIso_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:25:22.885153+00:00
-- url     : https://prove2.me/theorems/e495f87e-4acb-5b50-bbca-ac1b73465a2e
-- title:
--   Prof Coh: homology Map pi Map pi Homology Iso hom
-- statement:
--   The Prof Coh construction uses the homology Map pi Map pi Homology Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology.lean#L32-L43

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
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
variable {k : Type u} [CommRing k] {ι : Type u}

theorem GroundTheory.ProfCoh.homologyMap_piMap_piHomologyIso_hom {K K' : ι → CochainComplex (ModuleCat.{u} k) ℕ}
    (g : ∀ v, K v ⟶ K' v) (n : ℕ) :
    HomologicalComplex.homologyMap (piMap g) n ≫ (piHomologyIso K' n).hom =
      (piHomologyIso K n).hom ≫ ModuleCat.ofHom (LinearMap.pi fun v =>
        (HomologicalComplex.homologyMap (g v) n).hom.comp (LinearMap.proj v)) := by sorry
