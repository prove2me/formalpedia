-- Prove2me | Theorems.hex_fa.hex_80.Thm_GlobalTheory_HTLat_KerShape_bLie_mem_W_and_tateGt
-- name    : GlobalTheory.HTLat.KerShape.bLie_mem_W_and_tateGt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:21:46.825862+00:00
-- url     : https://prove2.me/theorems/fa808239-56b3-5104-afc7-917350343a53
-- title:
--   Ker Shape: b Lie mem W and tate Gt
-- statement:
--   The Ker Shape construction uses the b Lie mem W and tate Gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichPointProperty.lean#L12-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichPointProperty.lean#L12-L73

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwich
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_af.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichPointProperty
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.KerShape

theorem GlobalTheory.HTLat.KerShape.bLie_mem_W_and_tateGt (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C]
    [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O]
    [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ]
    (P : Point p v O Λ) [IsDomain O] (ε : PreTilt O p)
    (hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε) (H : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.HodgeTateSandwichAt hε)
    (G : PDivGroup p O) (e : G.Tate ≃ₗ[ℤ_[p]] P.tateGt) (l : LieG P.Gt ≃ G.Lie)
    (c : P.T →ₗ[ℤ_[p]] G.dual.Tate) (ζ : (PDivGroup.mu p O).Tate) (φ : G ⟶ G.dual)
    (hζ : Function.Bijective (fun a : ℤ_[p] => a • ζ))
    (hc : ∀ s t, pairing G O s (c t) = pairT P.A P.eps (e s : P.T) t • ζ)
    (hl : ∀ x t, l x (dlog (G := G) (c t)) = (P.al₀ t).1 x)
    (hφ : ∀ s s' : G.Tate, pairing G O s (tateMap G G.dual O φ s') =
      pairT P.A P.eps (e s : P.T) (e s' : P.T) • ζ)
    (x : LieG P.Gt) : P.bLie x ∈ P.W ∧ P.bLie x ∈ P.tateGt.baseChange C := by sorry
