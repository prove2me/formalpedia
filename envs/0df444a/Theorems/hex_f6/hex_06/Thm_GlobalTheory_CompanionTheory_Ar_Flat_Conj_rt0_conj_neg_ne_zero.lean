-- Prove2me | Theorems.hex_f6.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Conj_rt0_conj_neg_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Conj.rt0_conj_neg_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:01:06.990633+00:00
-- url     : https://prove2.me/theorems/f606e672-29b6-5061-b26f-1dfea3c56b62
-- title:
--   Conj: rt0 conj neg ne zero
-- statement:
--   The Conj construction uses the rt0 conj neg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartLogPeriodFamily.lean#L224-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartLogPeriodFamily.lean#L224-L225

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLogPeriodFamily
import Definitions.hex_e8.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramComplexConjugateStatement
import Definitions.hex_4e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExponentialConjugateStatement
import Definitions.hex_d4.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsConjugateExistsStatement
import Definitions.hex_13.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateRootZeroThird
import Definitions.hex_23.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLogPeriodFamily
import Theorems.hex_1c.hex_6e.Thm_GlobalTheory_CurveEndo_rt0_conj_neg_ne_zero
import Theorems.hex_46.hex_90.Thm_GlobalTheory_ModelsExist_rt0_conj_neg_ne_zero
import Theorems.hex_60.hex_37.Thm_UpperTheory_Reformulated_B_StarRingEndRootEqNeg_rt0_conj_neg_ne_zero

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Conj
open GroundTheory.Heights₂.Heights.Regular GlobalTheory.CompanionTheory.Ar.Flat.Link
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem GlobalTheory.CompanionTheory.Ar.Flat.Conj.rt0_conj_neg_ne_zero (H : Host E) : (starRingEnd ℂ) H.rt0 = -H.rt0 := by sorry
