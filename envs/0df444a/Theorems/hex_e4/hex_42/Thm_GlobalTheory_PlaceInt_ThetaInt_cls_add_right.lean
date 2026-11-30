-- Prove2me | Theorems.hex_e4.hex_42.Thm_GlobalTheory_PlaceInt_ThetaInt_cls_add_right
-- name    : GlobalTheory.PlaceInt.ThetaInt.cls_add_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:58:49.784055+00:00
-- url     : https://prove2.me/theorems/e4420daa-15b3-545d-838c-042ba597dfe6
-- title:
--   Theta Int: cls add right
-- statement:
--   The Theta Int construction uses the cls add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L142-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L142-L167

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {h : PS K 2 d}

theorem GlobalTheory.PlaceInt.ThetaInt.cls_add_right (hi : Function.Injective (algebraMap V K)) (hh : B.IsCanonGauge K h) {n : ℕ}
    (a b c : Pt V n d) (ha : GP a) (hb : GP b) (hc : GP c) :
    cls K hi h a (addOf B.G.F b c) = cls K hi h a b + cls K hi h a c := by sorry
