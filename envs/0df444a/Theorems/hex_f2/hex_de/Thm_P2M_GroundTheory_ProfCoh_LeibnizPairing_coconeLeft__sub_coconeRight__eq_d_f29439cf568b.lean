-- Prove2me | Theorems.hex_f2.hex_de.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__sub_coconeRight__eq_d_f29439cf568b
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__sub_coconeRight__eq_d_f29439cf568b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:05.737657+00:00
-- url     : https://prove2.me/theorems/f2deb5b2-44a7-52a0-a4ee-64f454a597ef
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  sub cocone Right  eq d f29439cf568b: P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  sub cocone Right  eq d f29439cf568b
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  sub cocone Right  eq d f29439cf568b construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left  sub cocone Right  eq d f29439cf568b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConeSymmetry.lean#L98-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/ConeSymmetry.lean#L98-L116

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry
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
open GroundTheory.ProfCoh.LeibnizPairing
variable {LA LB LC : CochainComplex (ModuleCat.{u} k) ℕ} (μLL : LeibnizPairing LA LB LC)
variable {KA KB KC LA' LB' : CochainComplex (ModuleCat.{u} k) ℕ} {fA : KA ⟶ LA} {fB : KB ⟶ LB}
  (ρA : KA ⟶ LA') (ρB : KB ⟶ LB') (μL : LeibnizPairing LA LB' LC) (μR : LeibnizPairing LA' LB LC)
  (hLL : ∀ {r s n : ℕ} (h : r + s = n) (u : LA.X r) (y : KB.X s),
    μL.μ h u ((ρB.f s).hom y) = μLL.μ h u ((fB.f s).hom y))
  (hRR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (w : LB.X s),
    μR.μ h ((ρA.f r).hom x) w = μLL.μ h ((fA.f r).hom x) w)
variable {fC : KC ⟶ LC} (μK : LeibnizPairing KA KB KC)
  (hL : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (y : KB.X s),
    (fC.f n).hom (μK.μ h x y) = μL.μ h ((fA.f r).hom x) ((ρB.f s).hom y))
  (hR : ∀ {r s n : ℕ} (h : r + s = n) (x : KA.X r) (y : KB.X s),
    (fC.f n).hom (μK.μ h x y) = μR.μ h ((ρA.f r).hom x) ((fB.f s).hom y))
include hLL hRR

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__sub_coconeRight__eq_d_f29439cf568b {r s m : ℕ} (h : r + s = m + 1)
    (X : (mappingCoconeNat fA).X r) (Y : (mappingCoconeNat fB).X s)
    (hX : (mappingCoconeNatD fA r).hom X = 0) (hY : (mappingCoconeNatD fB s).hom Y = 0) :
    ∃ W : (mappingCoconeNat fC).X m,
      coconeLeftμ μL ρB μK (f := fA) (f' := fC) h X (((mappingCoconeNat.fst fB).f s).hom Y) -
        coconeRightμ μR ρA μK (f := fB) (f' := fC) h (((mappingCoconeNat.fst fA).f r).hom X) Y =
      (mappingCoconeNatD fC m).hom W := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«coconeLeftμ_sub_coconeRightμ_eq_d» := P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft__sub_coconeRight__eq_d_f29439cf568b
