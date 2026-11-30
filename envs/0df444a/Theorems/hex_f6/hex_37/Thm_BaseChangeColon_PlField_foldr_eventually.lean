-- Prove2me | Theorems.hex_f6.hex_37.Thm_BaseChangeColon_PlField_foldr_eventually
-- name    : BaseChangeColon.PlField.foldr_eventually
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:02:03.973264+00:00
-- url     : https://prove2.me/theorems/f63767bf-bd4a-5f3a-95f3-716ecce0d71c
-- title:
--   Pl Field: foldr eventually
-- statement:
--   The Pl Field construction uses the foldr eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLComapBaseExtension.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLComapBaseExtension.lean#L15-L26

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
variable {K : Type}

theorem BaseChangeColon.PlField.foldr_eventually (c : ℤ) (L : List (K → ℤ)) {f g : (K → ℤ) → ℤ}
    (h : ∀ᶠ m in Filter.atTop, f m = c * g m) :
    ∀ᶠ m in Filter.atTop, L.foldr diffStep f m = c * L.foldr diffStep g m := by sorry
