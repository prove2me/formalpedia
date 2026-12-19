-- Prove2me | Theorems.hex_f1.hex_2b.Thm_PositivityTheory_Xgn_A_ck_flag_sum_classList_mapDomain
-- name    : PositivityTheory.Xgn.A_ck_flag_sum.classList_mapDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T04:03:15.488645+00:00
-- url     : https://prove2.me/theorems/f12bbd86-cdda-527e-8d04-197dafd69ced
-- title:
--   A ck flag sum: class List map Domain
-- statement:
--   The A ck flag sum construction uses the class List map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XCkFlagSum.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XCkFlagSum.lean#L13-L16

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_bc.hex_b8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCkFlagSum
import Theorems.hex_c9.hex_0e.Thm_GroundTheory_Arith_SchemeCoh_CechOrdered_Supp_mapDomain
import Theorems.hex_ee.hex_38.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classList_mapDomain_596b3c63997b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_ck_flag_sum

theorem PositivityTheory.Xgn.A_ck_flag_sum.classList_mapDomain {K σ τ : Type} (cls : τ → K → ℤ) (e : σ → τ) (μ : σ →₀ ℕ) :
    classList cls (Finsupp.mapDomain e μ) = classList (cls ∘ e) μ := by sorry
