-- Prove2me | Theorems.hex_fc.hex_6c.Thm_GroundTheory_ProfCoh_cocycle_components
-- name    : GroundTheory.ProfCoh.cocycle_components
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T00:44:46.834726+00:00
-- url     : https://prove2.me/theorems/fc6cdd39-0e02-5581-a8bb-474b91f524cf
-- title:
--   Prof Coh: cocycle components
-- statement:
--   The Prof Coh construction uses the cocycle components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L565-L572
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L565-L572

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)

theorem GroundTheory.ProfCoh.cocycle_components {n : ℕ} (p : (compactCochains φ A Aᵥ a).X (n + 1))
    (hp : ((compactCochains φ A Aᵥ a).d (n + 1) (n + 1 + 1)).hom p = 0) :
    ((cochainsComplex A).d (n + 1) (n + 1 + 1)).hom (coconeFst (localRes φ A Aᵥ a) p) = 0 ∧
      ((localRes φ A Aᵥ a).f (n + 1)).hom (coconeFst (localRes φ A Aᵥ a) p) -
        ((piComplex fun v => cochainsComplex (Aᵥ v)).d n (n + 1)).hom (coconeSndSucc (localRes φ A Aᵥ a) p) = 0 := by sorry
