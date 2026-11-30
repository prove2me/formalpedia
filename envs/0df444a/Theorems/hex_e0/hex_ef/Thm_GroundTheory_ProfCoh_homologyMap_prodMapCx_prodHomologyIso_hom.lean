-- Prove2me | Theorems.hex_e0.hex_ef.Thm_GroundTheory_ProfCoh_homologyMap_prodMapCx_prodHomologyIso_hom
-- name    : GroundTheory.ProfCoh.homologyMap_prodMapCx_prodHomologyIso_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:55.168132+00:00
-- url     : https://prove2.me/theorems/e0ef8c6b-59d1-50b5-ad76-80f1c03c739c
-- title:
--   Prof Coh: homology Map prod Map Cx prod Homology Iso hom
-- statement:
--   The Prof Coh construction uses the homology Map prod Map Cx prod Homology Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L88-L101

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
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

theorem GroundTheory.ProfCoh.homologyMap_prodMapCx_prodHomologyIso_hom {M N M' N' : CochainComplex (ModuleCat.{u} k) ℕ}
    (f : M ⟶ M') (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap (prodMapCx f g) n ≫ (prodHomologyIso M' N' n).hom =
      (prodHomologyIso M N n).hom ≫ ModuleCat.ofHom
        ((HomologicalComplex.homologyMap f n).hom.prodMap (HomologicalComplex.homologyMap g n).hom) := by sorry
