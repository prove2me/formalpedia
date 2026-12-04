-- Prove2me | Theorems.hex_f6.hex_ce.Thm_GlobalTheory_StdUnn_Frame_exists_frame_ring
-- name    : GlobalTheory.StdUnn.Frame.exists_frame_ring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:07:56.210291+00:00
-- url     : https://prove2.me/theorems/f6ceecd2-5870-58eb-a0ef-c597528de97d
-- title:
--   Frame: exists frame ring
-- statement:
--   The Frame construction uses the exists frame ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BlockMatrixTwoByTwoFinStandardSkewMap.lean#L113-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BlockMatrixTwoByTwoFinStandardSkewMap.lean#L113-L173

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_4c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockMatrixTwoByTwoFinStandardSkewMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.Frame
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
variable {H K : Matrix (Fin n) (Fin n) R} {e e' t t' : R}

theorem GlobalTheory.StdUnn.Frame.exists_frame_ring (c : R →+* R) (hc : ∀ x, c (c x) = x) (p : R → Prop) (p0 : p 0) (p1 : p 1)
    (pmul : ∀ {x y}, p x → p y → p (x * y)) (pneg : ∀ {x}, p x → p (-x)) (pc : ∀ {x}, p x → p (c x))
    (Hm : GL (Fin n) R) (hH' : (Hm.1.map c)ᵀ = Hm.1) (hI1 : ∀ i j, p (Hm.1 i j)) (hI2 : ∀ i j, p ((Hm⁻¹).1 i j))
    (m : R) (hm : c m = -m) (u ε : Rˣ) (t : R) (hs1 : (ε : R) * u * c u = m) (hs2 : p ε) (hs3 : p (ε⁻¹ : Rˣ))
    (ht1 : t + c t = 1) (ht2 : p t) :
    ∃ M M' : GL (Fin (n + n)) R, (M.1.map c)ᵀ * blk4 Hm.1 0 0 (-Hm.1) * M.1 = m • blk4 0 1 (-1) 0 ∧
      (∀ i j : Fin n, M.1 (finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin n)) (finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin n)) =
        M.1 (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin n)) (finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin n))) ∧
      ((∀ i j, p (M'.1 i j)) ∧ ∀ i j, p ((M'⁻¹).1 i j)) ∧ M.1 = (u : R) • M'.1 ∧
      ∀ (S : Type) [CommRing S] (f : R →+* S), (Hm.1 * Hm.1).map f = 1 → f (ε * c ε) = 4 → f (2 * t) = 1 →
        ((M.1.map c)ᵀ * M.1).map f = f (2 * u * c u) • 1 := by sorry
