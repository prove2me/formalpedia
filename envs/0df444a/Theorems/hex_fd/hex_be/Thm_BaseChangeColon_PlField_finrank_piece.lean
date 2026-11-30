-- Prove2me | Theorems.hex_fd.hex_be.Thm_BaseChangeColon_PlField_finrank_piece
-- name    : BaseChangeColon.PlField.finrank_piece
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:02:13.951134+00:00
-- url     : https://prove2.me/theorems/fdbe15c1-cb01-55c3-bc3f-1dcc9367b61f
-- title:
--   Pl Field: finrank piece
-- statement:
--   The Pl Field construction uses the finrank piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLComapBaseExtension.lean#L188-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLComapBaseExtension.lean#L188-L220

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V' : Ideal (MRing ι F'))
variable {V'}
omit [Fintype K]

theorem BaseChangeColon.PlField.finrank_piece {m : K → ℕ}
    (h : ∀ q : MRing ι F', IsMultiHomog q m →
      ∃ p : MRing ι F, IsMultiHomog p m ∧ q - MvPolynomial.map (algebraMap F F') p ∈ V') :
    Module.finrank F (gradedPiece (V'.comap (MvPolynomial.map (algebraMap F F'))) m) =
      Module.finrank F F' * Module.finrank F' (gradedPiece V' m) := by sorry
