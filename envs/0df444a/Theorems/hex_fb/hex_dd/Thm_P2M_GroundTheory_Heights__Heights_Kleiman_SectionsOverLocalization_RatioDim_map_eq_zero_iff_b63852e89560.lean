-- Prove2me | Theorems.hex_fb.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_map_eq_zero_iff_b63852e89560
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_map_eq_zero_iff_b63852e89560
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:07:11.111578+00:00
-- url     : https://prove2.me/theorems/fbddbea0-ac5a-519c-8c54-8ec2c16b1c88
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim map eq zero iff b63852e89560: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim map eq z
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim map eq zero iff b63852e89560 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Ratio Dim map eq zero iff b63852e89560 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAlgebraicAdjoin.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAlgebraicAdjoin.lean#L43-L46

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
attribute [local instance] graphIdxFintype
variable {k : Type} [Field k] {N m : ℕ}
variable (W : Ideal (NumbersDVR.MRing (graphIdx N m) k))

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_map_eq_zero_iff_b63852e89560 (f : NumbersDVR.MRing (graphIdx N m) k) :
    algebraMap (NumbersDVR.MRing (graphIdx N m) k ⧸ W) (FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W))
      (Ideal.Quotient.mk W f) = 0 ↔ f ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RatioDim».«map_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_map_eq_zero_iff_b63852e89560
