-- Prove2me | Theorems.hex_df.hex_61.Thm_GroundTheory_ProfCoh_d_coconeMkSucc
-- name    : GroundTheory.ProfCoh.d_coconeMkSucc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:46.121157+00:00
-- url     : https://prove2.me/theorems/df6121a3-a2b6-579f-b2ae-2bb78f483d8b
-- title:
--   Prof Coh: d cocone Mk Succ
-- statement:
--   The Prof Coh construction uses the d cocone Mk Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L434-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L434-L440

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
variable {k : Type u} [CommRing k] {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)

theorem GroundTheory.ProfCoh.d_coconeMkSucc {n : ℕ} (x : K.X (n + 1)) (y : L.X n) :
    ((mappingCoconeNat f).d (n + 1) (n + 1 + 1)).hom (coconeMkSucc f x y) =
      coconeMkSucc f ((K.d (n + 1) (n + 1 + 1)).hom x) ((f.f (n + 1)).hom x - (L.d n (n + 1)).hom y) := by sorry
