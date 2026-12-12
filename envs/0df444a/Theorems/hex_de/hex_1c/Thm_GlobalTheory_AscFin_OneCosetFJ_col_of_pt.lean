-- Prove2me | Theorems.hex_de.hex_1c.Thm_GlobalTheory_AscFin_OneCosetFJ_col_of_pt
-- name    : GlobalTheory.AscFin.OneCosetFJ.col_of_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:10.677095+00:00
-- url     : https://prove2.me/theorems/de1cc3e6-1e6f-5e59-98f5-df7875aaea3c
-- title:
--   One Coset FJ: col of pt
-- statement:
--   The One Coset FJ construction uses the col of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiLevelOneCosetAtGoodPlace.lean#L73-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiLevelOneCosetAtGoodPlace.lean#L73-L110

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProof
import Definitions.hex_ad.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionSelfDualWittSplitAtPlace
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePoint
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrbitAny
import Definitions.hex_c8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiLevelOneCosetAtGoodPlace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.OneCosetFJ
open GlobalTheory.FinPl (Pl colMul)
open GlobalTheory.FinPl.SuppShift
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {V V₀ W W₀ : HSp D} {ρ σ : ℕ} {dV : HypDec V V₀ ρ} {dW : HypDec W W₀ σ}
  {p : Pieces V₀ W W₀ ρ σ} {x : Mx D W.rank ρ} {y : Mx D V₀.rank σ} {LV : Lat V} {LV₀ : Lat V₀} {LW : Lat W} {LW₀ : Lat W₀}
  {v : Pl D}
set_option maxHeartbeats 1600000

theorem GlobalTheory.AscFin.OneCosetFJ.col_of_pt (hG : GoodAt dV dW x ψ LV LV₀ LW LW₀ v) (hS : StdAt dV dW p LV LW v) {r g κ : GA D W}
    (hr : r ∈ Rgrp W x) (hκ : InK W LW (· = v) κ) (hC : Cond dW p x y ψ (· = v) (r * g * κ))
    (q : Mx D W.rank W.rank) (hq : ∀ z ∈ latV W LW (· = v), q *ᵥ z ∈ latV W LW (· = v)) (i : Fin ρ)
    (hi : ∀ j < i, ∀ k, (q ⬝ (mt W g⁻¹ ⬝ x)) k j = 0) (c : AE D) (hc : colMul dV.jX i c ∈ latV V LV (· = v)) :
    colMul (q ⬝ (mt W g⁻¹ ⬝ x)) i c ∈ latA W LW (· = v) := by sorry
