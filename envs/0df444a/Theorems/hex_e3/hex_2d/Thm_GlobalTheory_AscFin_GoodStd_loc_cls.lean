-- Prove2me | Theorems.hex_e3.hex_2d.Thm_GlobalTheory_AscFin_GoodStd_loc_cls
-- name    : GlobalTheory.AscFin.GoodStd.loc_cls
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:25:24.104624+00:00
-- url     : https://prove2.me/theorems/e32d16bb-fd35-5437-8238-afe5b1b4ea06
-- title:
--   Good Std: loc cls
-- statement:
--   The Good Std construction uses the loc cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesGoodRowGrids.lean#L94-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesGoodRowGrids.lean#L94-L116

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroup
import Definitions.hex_5b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalOrbitPointEqBesselBasePoint
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_5c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoxDepthDataMulLineVacuaBesselLevelStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiDepthDatumMulLineVacuumIsVacuumStatement
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumConjugationDictionaryRowGridStatement
import Definitions.hex_06.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingConditionsOfFlatMapWeilActionNeZeroStatement
import Definitions.hex_e8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLevelOneCosetAtExceptionalPlacesStatement
import Definitions.hex_19.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneCosetDecompositionStatementStatement
import Definitions.hex_c9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPositionOffBadPlacesFromBesselLevelStatement
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardFramesSuccessiveLevelsStatement
import Definitions.hex_fb.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthCongruenceSubgroupCompactOpenPlacesToAdelesStatement
import Definitions.hex_bb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastSeesawLatticesNonzeroLineVacuaStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_53.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatMapNonvanishingConditionLocaliseStatement
import Definitions.hex_37.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnfoldingFlatMapNeZeroFullRankStatement
import Definitions.hex_67.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPlaceOneCosetOfBesselLevelStatement
import Definitions.hex_03.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiLevelOneCosetAtGoodPlaceStatement
import Definitions.hex_0e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiMixedPiecesAdmissibleStatement
import Definitions.hex_e7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepPiecesAdmissibleSplitsStatement
import Definitions.hex_78.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleMixedModelClassStableFlatVacuaStatement
import Definitions.hex_ea.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleMixedModelSupportedClassSubsetSplitLatticeStatement
import Definitions.hex_84.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeStabilizerAtPlaceMemDepthCongruenceGridNoStatement
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesGoodRowGrids
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_0f.hex_3e.Thm_GlobalTheory_Unf_FB_mul_mul_mul_of_gram
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.Unf.FB (selFirst lastE mul_mul_mul_of_gram)
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.GoodStd
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.AscFin.GoodStd.loc_cls {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ) (s : Step ψ V V₀ W W₀ ρ σ)
    (x : Mx D W.rank ρ) (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E) (hx : x = rat x₀) (y : Mx D V₀.rank σ)
    (p : Pieces V₀ W W₀ ρ σ) (Γ : AddSubgroup (WO V W)) (K : Subgroup (GA D W)) (hψ : IsStdChar D ψ (-1))
    (hli : LinearIndependent D.host.E x₀.transpose) (hp : p.Is dV dW x ψ) (hs : Splits dV dW p x y ψ Γ)
    (hfin : K ≤ GfC W) (hcpt : IsCompact (K : Set (GA D W)))
    (hopn : IsOpen ((K.subgroupOf (GfC W) : Subgroup (GfC W)) : Set (GfC W)))
    (hfix : ∀ f, VacG ψ V W Γ f → ∀ k ∈ K, s.om (1, k) f = f)
    (hsupp : ∀ h, Cond dW p x y ψ (fun _ => True) h → (∀ κ ∈ K, Cond dW p x y ψ (fun _ => True) (h * κ)) →
      ∃ r ∈ Rgrp W x, ∃ a ∈ GinfC W, ∃ k ∈ K, h = r * a * k) :
    Loc dV dW s x y (cls dV dW p x y ψ) p.Γ₀ K ∧ ∀ Φ ∈ cls dV dW p x y ψ, VacG ψ V W Γ Φ := by sorry
