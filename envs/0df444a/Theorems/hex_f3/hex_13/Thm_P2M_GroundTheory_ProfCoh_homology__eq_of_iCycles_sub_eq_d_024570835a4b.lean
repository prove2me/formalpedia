-- Prove2me | Theorems.hex_f3.hex_13.Thm_P2M_GroundTheory_ProfCoh_homology__eq_of_iCycles_sub_eq_d_024570835a4b
-- name    : P2M_GroundTheory_ProfCoh_homology__eq_of_iCycles_sub_eq_d_024570835a4b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:45:45.437624+00:00
-- url     : https://prove2.me/theorems/f313eb76-60d7-51df-a63c-8f9e1aa97aa6
-- title:
--   P2 M Ground Theory Prof Coh homology  eq of i Cycles sub eq d 024570835a4b: P2 M Ground Theory Prof Coh homology  eq of i Cycles sub eq d 024570835a4b
-- statement:
--   The P2 M Ground Theory Prof Coh homology  eq of i Cycles sub eq d 024570835a4b construction uses the P2 M Ground Theory Prof Coh homology  eq of i Cycles sub eq d 024570835a4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L102-L108

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {KA LA KC LC N LN KA' LA' KC' LC' N' LN' : CochainComplex (ModuleCat.{u} k) ℕ}
  {fA : KA ⟶ LA} {fC : KC ⟶ LC} {ρ : N ⟶ LN}
  {fA' : KA' ⟶ LA'} {fC' : KC' ⟶ LC'} {ρ' : N' ⟶ LN'}
  {αA : KA ⟶ KA'} {βA : LA ⟶ LA'} {αC : KC ⟶ KC'} {βC : LC ⟶ LC'} {αN : N ⟶ N'}
  {βN : LN ⟶ LN'}
  (hA : Homotopy (fA ≫ βA) (αA ≫ fA')) (hC : Homotopy (fC ≫ βC) (αC ≫ fC'))
  (hN : Homotopy (ρ ≫ βN) (αN ≫ ρ'))
  (μL : LeibnizPairing LA LN LC) (μK : LeibnizPairing KA N KC)
  (μL' : LeibnizPairing LA' LN' LC') (μK' : LeibnizPairing KA' N' KC')

theorem P2M_GroundTheory_ProfCoh_homology__eq_of_iCycles_sub_eq_d_024570835a4b (P : CochainComplex (ModuleCat.{u} k) ℕ)
    {m : ℕ} (a b : P.cycles (m + 1)) (c : P.X m)
    (h : (P.iCycles (m + 1)).hom a - (P.iCycles (m + 1)).hom b = (P.d m (m + 1)).hom c) :
    (P.homologyπ (m + 1)).hom a = (P.homologyπ (m + 1)).hom b := by sorry

alias «GroundTheory».«ProfCoh».«homologyπ_eq_of_iCycles_sub_eq_d» := P2M_GroundTheory_ProfCoh_homology__eq_of_iCycles_sub_eq_d_024570835a4b
