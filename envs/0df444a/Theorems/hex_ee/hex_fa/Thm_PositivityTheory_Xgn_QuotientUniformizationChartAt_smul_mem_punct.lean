-- Prove2me | Theorems.hex_ee.hex_fa.Thm_PositivityTheory_Xgn_QuotientUniformizationChartAt_smul_mem_punct
-- name    : PositivityTheory.Xgn.QuotientUniformizationChartAt.smul_mem_punct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:15:50.67528+00:00
-- url     : https://prove2.me/theorems/eefaa0bb-434d-5ad5-90b0-f5c9c7f9358f
-- title:
--   Quotient Uniformization Chart At: smul mem punct
-- statement:
--   The Quotient Uniformization Chart At construction uses the smul mem punct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/QuotientUniformizationChartAt.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/QuotientUniformizationChartAt.lean#L46-L50

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_a6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_81.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicCoordsOfGenericPointStatement
import Definitions.hex_03.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscOverNumberFieldRingStatement
import Definitions.hex_a7.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryDiscMapEmbeddingFixedStatement
import Definitions.hex_9a.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpenStatement
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscInAffineOpenStatement
import Definitions.hex_6e.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapTangentCoordinatesStatement
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
import Definitions.hex_35.hex_db.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationChartAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationChartAt

theorem PositivityTheory.Xgn.QuotientUniformizationChartAt.smul_mem_punct {n a : ℕ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {u : Fin n → ℂ}
    (hu : u ∈ Flat.punct n a 1) : (ρ : ℂ) • u ∈ Flat.punct n a 1 := by sorry
