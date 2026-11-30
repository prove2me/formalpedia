-- Prove2me | Theorems.hex_e6.hex_93.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_one_tangent_sum
-- name    : PositivityTheory.Xgf.TwoTangentVectors.retraction_one_tangent_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:56:10.083767+00:00
-- url     : https://prove2.me/theorems/e6933189-3c8e-5be7-8515-063bb524dd72
-- title:
--   Two Tangent Vectors: retraction one tangent sum
-- statement:
--   The Two Tangent Vectors construction uses the retraction one tangent sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RetractionTwoProjectionOne.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RetractionTwoProjectionOne.lean#L130-L132

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)

theorem PositivityTheory.Xgf.TwoTangentVectors.retraction_one_tangent_sum {v v' : epsAt x ⟶ G} (hv' : IsTanAt G x v') : retractionOne x ≫ V2 x v v' = v := by sorry
