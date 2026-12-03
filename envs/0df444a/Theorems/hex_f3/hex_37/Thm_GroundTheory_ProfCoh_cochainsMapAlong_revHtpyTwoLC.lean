-- Prove2me | Theorems.hex_f3.hex_37.Thm_GroundTheory_ProfCoh_cochainsMapAlong_revHtpyTwoLC
-- name    : GroundTheory.ProfCoh.cochainsMapAlong_revHtpyTwoLC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:47.725156+00:00
-- url     : https://prove2.me/theorems/f3377096-adaa-5a90-bc3c-517c5d888aa8
-- title:
--   Prof Coh: cochains Map Along rev Htpy Two LC
-- statement:
--   The Prof Coh construction uses the cochains Map Along rev Htpy Two LC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L350-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L350-L363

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
  {A : Rep.{u} k G} [IsDiscreteRep A] {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ψ : H →* G) (hψ : Continuous ψ) {B : Rep.{u} k H} [IsDiscreteRep B] (f : Rep.res ψ A ⟶ B)

theorem GroundTheory.ProfCoh.cochainsMapAlong_revHtpyTwoLC (x : (cochainsComplex A).X 2) :
    ((cochainsMapAlong ψ hψ f).f 1).hom (revHtpyTwoLC x) =
      revHtpyTwoLC (((cochainsMapAlong ψ hψ f).f 2).hom x) := by sorry
