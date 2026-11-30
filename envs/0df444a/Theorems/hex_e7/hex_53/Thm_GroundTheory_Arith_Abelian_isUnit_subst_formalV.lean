-- Prove2me | Theorems.hex_e7.hex_53.Thm_GroundTheory_Arith_Abelian_isUnit_subst_formalV
-- name    : GroundTheory.Arith.Abelian.isUnit_subst_formalV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:40:36.18036+00:00
-- url     : https://prove2.me/theorems/e753476b-aced-58ae-a212-d7cd789334d8
-- title:
--   Abelian: is Unit subst formal V
-- statement:
--   The Abelian construction uses the is Unit subst formal V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L422-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L422-L430

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

theorem GroundTheory.Arith.Abelian.isUnit_subst_formalV {τ : Type*} {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) : IsUnit (PowerSeries.subst u (formalV W)) := by sorry
