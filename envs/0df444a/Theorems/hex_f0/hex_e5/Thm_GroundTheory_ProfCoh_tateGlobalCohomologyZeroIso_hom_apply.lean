-- Prove2me | Theorems.hex_f0.hex_e5.Thm_GroundTheory_ProfCoh_tateGlobalCohomologyZeroIso_hom_apply
-- name    : GroundTheory.ProfCoh.tateGlobalCohomologyZeroIso_hom_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:18:12.89794+00:00
-- url     : https://prove2.me/theorems/f0e5707d-9117-5d00-85a9-4e72157b9709
-- title:
--   Prof Coh: tate Global Cohomology Zero Iso hom apply
-- statement:
--   The Prof Coh construction uses the tate Global Cohomology Zero Iso hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean#L155-L160

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
  (Aᵣ : ∀ w, Rep.{u} k (F w)) [∀ w, IsDiscreteRep (Aᵣ w)]
  (ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w)
omit [∀ w, TopologicalSpace (F w)] [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)]
  [∀ w, IsDiscreteRep (Aᵣ w)]

theorem GroundTheory.ProfCoh.tateGlobalCohomologyZeroIso_hom_apply (z : (tateGlobalComplex A Aᵣ).homology 0) :
    (tateGlobalCohomologyZeroIso A Aᵣ).hom.hom z =
      ((HomologicalComplex.homologyMap (prodFst _ _) 0).hom z,
        (degZeroHomologyIso (ModuleCat.of k (∀ w, Aᵣ w))).hom.hom
          ((HomologicalComplex.homologyMap (prodSnd _ _) 0).hom z)) := by sorry
