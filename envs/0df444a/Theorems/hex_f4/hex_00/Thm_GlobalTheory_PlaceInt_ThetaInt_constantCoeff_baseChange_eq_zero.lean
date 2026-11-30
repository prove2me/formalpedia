-- Prove2me | Theorems.hex_f4.hex_00.Thm_GlobalTheory_PlaceInt_ThetaInt_constantCoeff_baseChange_eq_zero
-- name    : GlobalTheory.PlaceInt.ThetaInt.constantCoeff_baseChange_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:16.450665+00:00
-- url     : https://prove2.me/theorems/f4003c3c-61f2-58cb-9d77-1b13b5a7906d
-- title:
--   Theta Int: constant Coeff base Change eq zero
-- statement:
--   The Theta Int construction uses the constant Coeff base Change eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L17-L20

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
omit [Algebra ℚ K]

theorem GlobalTheory.PlaceInt.ThetaInt.constantCoeff_baseChange_eq_zero {n : ℕ} {b : Pt V n d} (hb : GP b) : GP (mp K b) := by sorry
