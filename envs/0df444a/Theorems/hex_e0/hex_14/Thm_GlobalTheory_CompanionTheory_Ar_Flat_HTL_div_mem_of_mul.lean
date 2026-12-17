-- Prove2me | Theorems.hex_e0.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HTL_div_mem_of_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HTL.div_mem_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:12:49.175232+00:00
-- url     : https://prove2.me/theorems/e01493f3-7d13-56f9-bb20-47b9c2dc004f
-- title:
--   HTL: div mem of mul
-- statement:
--   The HTL construction uses the div mem of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateFreeCmTypeWeight.lean#L98-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateFreeCmTypeWeight.lean#L98-L121

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_e0.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeLowerStatement
import Definitions.hex_9a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeUpperStatement
import Definitions.hex_d2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTateStatement
import Definitions.hex_5a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHoldsStatement
import Definitions.hex_f8.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDifferentGeneratorsStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f9.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExtendLin
import Definitions.hex_af.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualActionStatement
import Definitions.hex_1c.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualActionCompatStatement
import Definitions.hex_16.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentIntegralOverRingStatement
import Definitions.hex_86.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentResidueIntegralityStatement
import Definitions.hex_9c.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentReductionAtPStatement
import Definitions.hex_9f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles Module GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HTL

theorem GlobalTheory.CompanionTheory.Ar.Flat.HTL.div_mem_of_mul (K : Type) [Field K] (B : Subring K) (ϖ : K) (N : ℕ) (G H Z : Matrix (Fin N) (Fin N) K) (hϖ : ϖ ≠ 0)
    (hH : ∀ i j, H i j ∈ B) (hZ : ∀ i j, Z i j ∈ B) (hGH : G * H = 1 + ϖ • Z) (v : Fin N → K) (hv : ∀ l, v l ∈ B)
    (hj : ∀ j, (∑ l, v l * G l j) / ϖ ∈ B) (i : Fin N) : v i / ϖ ∈ B := by sorry
