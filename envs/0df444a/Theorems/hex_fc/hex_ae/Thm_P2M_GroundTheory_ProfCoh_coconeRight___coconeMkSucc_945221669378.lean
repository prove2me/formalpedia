-- Prove2me | Theorems.hex_fc.hex_ae.Thm_P2M_GroundTheory_ProfCoh_coconeRight___coconeMkSucc_945221669378
-- name    : P2M_GroundTheory_ProfCoh_coconeRight___coconeMkSucc_945221669378
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T00:44:49.755287+00:00
-- url     : https://prove2.me/theorems/fcaee2f2-5836-5cbd-86a2-6e42f2c2d7e9
-- title:
--   P2 M Ground Theory Prof Coh cocone Right   cocone Mk Succ 945221669378: P2 M Ground Theory Prof Coh cocone Right   cocone Mk Succ 945221669378
-- statement:
--   The P2 M Ground Theory Prof Coh cocone Right   cocone Mk Succ 945221669378 construction uses the P2 M Ground Theory Prof Coh cocone Right   cocone Mk Succ 945221669378 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L459-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L459-L466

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

theorem P2M_GroundTheory_ProfCoh_coconeRight___coconeMkSucc_945221669378 {K' L' M M' : CochainComplex (ModuleCat.{u} k) ℕ} {f' : K' ⟶ L'}
    (μR : LeibnizPairing M' L L') (ρ : M ⟶ M') (μK : LeibnizPairing M K K')
    (hc : ∀ {r s n : ℕ} (h : r + s = n) (x : M.X r) (y : K.X s),
      (f'.f n).hom (μK.μ h x y) = μR.μ h ((ρ.f r).hom x) ((f.f s).hom y))
    {r s m : ℕ} (h : s + (r + 1) = m + 1) (h0 : s + r = m) (z : M.X s) (x : K.X (r + 1)) (y : L.X r) :
    (LeibnizPairing.coconeRight μR ρ μK hc).μ h z (coconeMkSucc f x y) =
      coconeMkSucc f' (μK.μ h z x) ((-1 : k) ^ s • μR.μ h0 ((ρ.f s).hom z) y) := by sorry

alias «GroundTheory».«ProfCoh».«coconeRight_μ_coconeMkSucc» := P2M_GroundTheory_ProfCoh_coconeRight___coconeMkSucc_945221669378
