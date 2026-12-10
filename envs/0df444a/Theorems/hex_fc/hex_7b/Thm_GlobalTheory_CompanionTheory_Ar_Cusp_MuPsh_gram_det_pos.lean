-- Prove2me | Theorems.hex_fc.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_MuPsh_gram_det_pos
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.MuPsh.gram_det_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:07:59.651651+00:00
-- url     : https://prove2.me/theorems/fc7b734e-5cf4-54b4-9071-178de5b0b0e7
-- title:
--   Mu Psh: gram det pos
-- statement:
--   The Mu Psh construction uses the gram det pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartPshPhMu.lean#L52-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartPshPhMu.lean#L52-L78

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_ff.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEigenFramePlurisubharmonicStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_54.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeBound
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBound
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_2c.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPshPhMu
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_8f.hex_c8.Thm_LevelTowerAlt_gram_det_pos
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.MuPsh
open ReciprocityTheory.AnForm.A (IsPsh)
open _root_.Metric
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.Cusp.MuPsh.gram_det_pos {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
    [Module (𝓞 E) Λ] (R : RiemLat E g Λ) {m : ℕ} (u : Fin m → Fin g → ℂ) (hu : LinearIndependent ℂ u) :
    0 < (R.gram u).det.re := by sorry
