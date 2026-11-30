-- Prove2me | Theorems.hex_e9.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_add
-- name    : GlobalTheory.CompanionTheory.Ar.RiemannLimit.cst_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:05:19.034316+00:00
-- url     : https://prove2.me/theorems/e9021e96-32be-5bad-8794-2ca29babe879
-- title:
--   Riemann Limit: cst add
-- statement:
--   The Riemann Limit construction uses the cst add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodLimit.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodLimit.lean#L29-L30

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_42.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasisStatement
import Definitions.hex_5e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBoundStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RiemannLimit
open GroundTheory.Heights₂.Heights.Regular

theorem GlobalTheory.CompanionTheory.Ar.RiemannLimit.cst_add {g : ℕ} (u v : Fin g → ℤ) : cst (u + v) = cst u + cst v := by sorry
