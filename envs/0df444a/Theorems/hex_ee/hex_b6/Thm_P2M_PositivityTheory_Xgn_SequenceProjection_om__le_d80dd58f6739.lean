-- Prove2me | Theorems.hex_ee.hex_b6.Thm_P2M_PositivityTheory_Xgn_SequenceProjection_om__le_d80dd58f6739
-- name    : P2M_PositivityTheory_Xgn_SequenceProjection_om__le_d80dd58f6739
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:01:06.534953+00:00
-- url     : https://prove2.me/theorems/eeb6c6c0-87ce-5ab9-99d3-80d64fcc7a8e
-- title:
--   P2 M Positivity Theory Xgn Sequence Projection om  le d80dd58f6739: P2 M Positivity Theory Xgn Sequence Projection om  le d80dd58f6739
-- statement:
--   The P2 M Positivity Theory Xgn Sequence Projection om  le d80dd58f6739 construction uses the P2 M Positivity Theory Xgn Sequence Projection om  le d80dd58f6739 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceProjectionExists.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceProjectionExists.lean#L121-L124

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceProjection
open GlobalTheory.CompanionTheory.Ar.HT
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  (D : HTChart A K c p R N V)

theorem P2M_PositivityTheory_Xgn_SequenceProjection_om__le_d80dd58f6739 : D.om' ≤ D.om := by sorry

alias «PositivityTheory».«Xgn».«SequenceProjection».«om'_le» := P2M_PositivityTheory_Xgn_SequenceProjection_om__le_d80dd58f6739
