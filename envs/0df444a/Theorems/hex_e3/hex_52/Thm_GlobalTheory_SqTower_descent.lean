-- Prove2me | Theorems.hex_e3.hex_52.Thm_GlobalTheory_SqTower_descent
-- name    : GlobalTheory.SqTower.descent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:44:23.743305+00:00
-- url     : https://prove2.me/theorems/e35246bc-40f1-5d08-9297-05e93d9a970b
-- title:
--   Sq Tower: descent
-- statement:
--   The Sq Tower construction uses the descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerOfThetaMatching.lean#L99-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerOfThetaMatching.lean#L99-L164

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStageConstantTriangleStatement
import Definitions.hex_b1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorOfStageTriangleStatement
import Definitions.hex_45.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepSecondStatement
import Definitions.hex_2e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirstStatement
import Definitions.hex_77.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfBaseStageStatement
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerOfThetaMatching
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ee.hex_9f.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_descent
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_ee.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_descent
import Theorems.hex_5c.hex_33.Thm_Formalism_MainNotions_G_descent
import Theorems.hex_b8.hex_67.Thm_Formalism_MainNotions_J_descent
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_f5.hex_66.Thm_Formalism_NG_descent
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_a0.hex_02.Thm_GlobalTheory_NormSign_descent
import Theorems.hex_bf.hex_5f.Thm_GlobalTheory_SatakeWeyl_descent
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SqTower
variable {D : D7} {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData Lc sc} {W : G.Weil} {μ₀ : T}

theorem GlobalTheory.SqTower.descent (hF : FacIn W) (hs : SmallIn W μ₀) (hb : BigIn W μ₀) (i j : Fin D.R.m) (Lf : T → ℂ → ℂ)
    (hL : ∀ t, IsHeckeL (nuH G t i j) (Lf t)) :
    ∀ (q p e : ℕ) {A A' WW : HSp D} (X : Tri T A A' WW) (c : T → ℂ), IsStageC W i j p q X → X.IsConst W.ψ W.θ c →
      A.rank = A'.rank + 2 * e → p ≤ e →
      ∃ (B B' WW₁ : HSp D) (Y : Tri T B B' WW₁) (cY : T → ℂ) (u : ℕ → T → ℂ) (κ : ℂ),
        IsStageC W i j 0 0 Y ∧ Y.IsConst W.ψ W.θ cY ∧ κ ≠ 0 ∧ (∀ k t, u k t ≠ 0 ∧ GlobalTheory.Square.StepRatio D.what₂.embLL (Qn G t) G.pl.S0 (condExp G.pl) (fun v => Ideal.absNorm v.asIdeal) (u k t) (u k μ₀)) ∧
        ∀ t, c t * ∏ k ∈ range q, Lf t ((e + k + 1 : ℕ) : ℂ) =
          κ * (∏ k ∈ range (p + q), u k t) * cY t * ∏ k ∈ range p, Lf t ((e + q - k : ℕ) : ℂ) := by sorry
