-- Prove2me | Theorems.hex_e8.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Conj_isRiem_of_chart
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Conj.isRiem_of_chart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T04:58:45.101563+00:00
-- url     : https://prove2.me/theorems/e8c9fe97-2242-5b61-a3ac-2540891c56ef
-- title:
--   Conj: is Riem of chart
-- statement:
--   The Conj construction uses the is Riem of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartLogPeriodFamily.lean#L74-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartLogPeriodFamily.lean#L74-L116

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
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.Conj.isRiem_of_chart {Xo : Moduli D l} {σ : KA l →+* ℂ} {n a : ℕ} (C : BdryChart Xo σ n a) (z : Fin n → ℂ)
    (Hm : Matrix (Fin C.g) (Fin C.g) ℂ) (h : (chart C).IsRiem (star z) Hm) :
    C.IsRiem z (Hm.map (starRingEnd ℂ)) := by sorry
