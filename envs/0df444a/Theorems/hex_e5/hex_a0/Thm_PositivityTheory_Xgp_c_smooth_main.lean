-- Prove2me | Theorems.hex_e5.hex_a0.Thm_PositivityTheory_Xgp_c_smooth_main
-- name    : PositivityTheory.Xgp.c_smooth.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:15:30.964474+00:00
-- url     : https://prove2.me/theorems/e5a03b8b-0162-5db7-843f-e8715aaa2999
-- title:
--   c smooth: main
-- statement:
--   The c smooth construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/NotMemTop.lean#L61-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/NotMemTop.lean#L61-L190

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_32.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFromOrbitCharts
import Definitions.hex_18.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloMapOfLocalProductCharts
import Definitions.hex_2b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwapStatement
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntryStatement
import Definitions.hex_48.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLowerUniBlockDiagFactorizationStatement
import Definitions.hex_c4.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionStatement
import Definitions.hex_f2.hex_05.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionRegularStatement
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpenStatement
import Definitions.hex_35.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionRegularStatement
import Definitions.hex_a0.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CardPIdxEqChooseStatement
import Definitions.hex_bb.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeEstimateStatement
import Definitions.hex_d9.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalDegreeBoundStatement
import Definitions.hex_04.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalNormComparisonStatement
import Definitions.hex_cf.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PRhoContinuousStatement
import Definitions.hex_61.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVSmul
import Definitions.hex_b8.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrabilityStatement
import Definitions.hex_b5.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorMulSelf
import Definitions.hex_3a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartImmersion
import Definitions.hex_39.hex_76.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_NotMemTop
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_7e.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Cover_main
import Theorems.hex_34.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Ext_main
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_main
import Theorems.hex_3c.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Onto_main
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Orb_main
import Theorems.hex_e4.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_PCont_main
import Theorems.hex_36.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_POpn_main
import Theorems.hex_f1.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_PtsBase_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_98.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Cover_main
import Theorems.hex_41.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Mem_main
import Theorems.hex_70.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Opn_main
import Theorems.hex_90.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Orb_main
import Theorems.hex_c9.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_30.hex_cc.Thm_UpperTheory_Reformulated_B_MinorDeterminants_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
open GlobalTheory.CompanionTheory.Ar.Cmp.SncRes GlobalTheory.CompanionTheory.Ar.PB.WMan.Gen
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_smooth

theorem PositivityTheory.Xgp.c_smooth.main : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n), d = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → ∀ (keep : Ψ × Fin N → Prop) (Kk : Type) [Fintype Kk] (ιk : Kk → Type) [∀ k, Fintype (ιk k)] (κ : Kk → K) (v : (Σ k, ιk k) → (Σ k, ι k)), IsBlockMap κ v → (∀ k, k ∈ Set.range κ ↔ ((∀ p, M.blk p ≠ some k) ∨ ∃ p, keep p ∧ M.blk p = some k)) → ∃ (e : ℕ) (R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e), ((∀ p, keep p) → e = d) ∧ ∃ pr : R.X → Rb.X, HoloMap R.A Rb.A pr ∧ (∀ x, ∃ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x ∧ SameOrbit (basePart M.blk z) (Rb.lift (pr x) (pr x))) ∧ ∀ x, ∃ (ψ : OpenPartialHomeomorph R.X (Fin e → ℂ)) (kb : Fin Rb.A.n) (σ : Fin n ↪ Fin e), IsCompatChart R.A ψ ∧ x ∈ ψ.source ∧ (∀ x' ∈ ψ.source, pr x' ∈ (Rb.A.chart kb).source ∧ ∀ i, Rb.A.chart kb (pr x') i = ψ x' (σ i)) := by sorry
