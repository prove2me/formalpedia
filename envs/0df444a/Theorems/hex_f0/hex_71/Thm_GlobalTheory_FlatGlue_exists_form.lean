-- Prove2me | Theorems.hex_f0.hex_71.Thm_GlobalTheory_FlatGlue_exists_form
-- name    : GlobalTheory.FlatGlue.exists_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:15.030335+00:00
-- url     : https://prove2.me/theorems/f0710203-e18b-5243-8e66-2f6406673f98
-- title:
--   Flat Glue: exists form
-- statement:
--   The Flat Glue construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodFormFromCharts.lean#L141-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodFormFromCharts.lean#L141-L187

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_bd.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartHolomorphicOnCover
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_f9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormPullbackClosed
import Definitions.hex_b6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatement
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_ee.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesFormType
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTransitionHolomorphicStatement
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTransitionDifferentiableStatement
import Definitions.hex_d8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartConjugateStatement
import Definitions.hex_98.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormConjStatement
import Definitions.hex_9a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosedStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodFormFromCharts
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_d0.hex_b7.Thm_GlobalTheory_AnArc_exists_form
import Theorems.hex_e5.hex_41.Thm_GlobalTheory_ArcIdentity_exists_form
import Theorems.hex_b6.hex_36.Thm_GlobalTheory_CM_SelfDualDatum_exists_form
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_a1.hex_c2.Thm_GlobalTheory_PeriodPoint_exists_form
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_PowerAdjoint_exists_form
import Theorems.hex_aa.hex_0a.Thm_GlobalTheory_Published_BismutKoehlerTorsionWith_flat
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_PullbackValuation_exists_form
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_bb.hex_88.Thm_GlobalTheory_SharpObj_exists_form
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_ThetaComplement_exists_form
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_ZH_PerpTorus_exists_form
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0 dflat herm)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas IsType IsReal Alt delAt dbarAt)
open GlobalTheory.ConjChart (conjCoord conjPts conjChart)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (riem flat)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.FlatGlue
variable {n m : ℕ}

theorem GlobalTheory.FlatGlue.exists_form (β : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ) (ha : ∀ ξ ζ, β ζ ξ = -β ξ ζ)
    (hI : ∀ ξ ζ, β (Complex.I • ξ) (Complex.I • ζ) = β ξ ζ) :
    ∃ α : Alt n, IsType 1 1 α ∧ IsReal α ∧ ∀ ξ ζ, eval₂ α ξ ζ = (β ξ ζ : ℝ) := by sorry
