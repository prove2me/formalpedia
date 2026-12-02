-- Prove2me | Theorems.hex_ed.hex_1e.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_eq_homology__d52173c07f7c
-- name    : P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_eq_homology__d52173c07f7c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:13:37.968315+00:00
-- url     : https://prove2.me/theorems/ed1e857f-52e7-5e34-aa4f-3f4721710886
-- title:
--   P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology eq homology  d52173c07f7c: P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology eq homology  d52173c07f7c
-- statement:
--   The P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology eq homology  d52173c07f7c construction uses the P2 M Ground Theory Prof Coh Leibniz Pairing cocone Left homology eq homology  d52173c07f7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupCone.lean#L27-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupCone.lean#L27-L60

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_55.hex_3b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupCone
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
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k] {K L K' L' N N' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L}
  {f' : K' ⟶ L'} (μL : LeibnizPairing L N' L') (ρ : N ⟶ N') (μK : LeibnizPairing K N K')
  (hc : ∀ {r s n : ℕ} (h : r + s = n) (x : K.X r) (z : N.X s),
    (f'.f n).hom (μK.μ h x z) = μL.μ h ((f.f r).hom x) ((ρ.f s).hom z))

theorem P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_eq_homology__d52173c07f7c {p s m : ℕ} (h : p + 1 + s = m + 1)
    (X : (mappingCoconeNat f).cycles (p + 1)) (e : N.cycles s) (q : K'.X m) (w : L'.cycles m)
    (hq : (K'.d m (m + 1)).hom q = μK.μ h (((mappingCoconeNat f).iCycles (p + 1)).hom X).1 ((N.iCycles s).hom e))
    (hw : (L'.iCycles m).hom w =
      μL.μ (show p + s = m by omega) (show L.X p from (((mappingCoconeNat f).iCycles (p + 1)).hom X).2)
        ((ρ.f s).hom ((N.iCycles s).hom e)) - (f'.f m).hom q) :
    (LeibnizPairing.coconeLeft μL ρ μK hc).homology h (((mappingCoconeNat f).homologyπ (p + 1)).hom X)
        ((N.homologyπ s).hom e) =
      (mappingCoconeNat.homologyδ f' m).hom ((L'.homologyπ m).hom w) := by sorry

alias «GroundTheory».«ProfCoh».«LeibnizPairing».«coconeLeft_homology_eq_homologyδ» := P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_eq_homology__d52173c07f7c
