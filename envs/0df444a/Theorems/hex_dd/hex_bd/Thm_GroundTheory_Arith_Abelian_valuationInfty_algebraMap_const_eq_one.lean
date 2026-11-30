-- Prove2me | Theorems.hex_dd.hex_bd.Thm_GroundTheory_Arith_Abelian_valuationInfty_algebraMap_const_eq_one
-- name    : GroundTheory.Arith.Abelian.valuationInfty_algebraMap_const_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:17:33.816579+00:00
-- url     : https://prove2.me/theorems/ddbd9a86-a93e-5dc5-8017-04a77f2825cc
-- title:
--   Abelian: valuation Infty algebra Map const eq one
-- statement:
--   The Abelian construction uses the valuation Infty algebra Map const eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L45-L48

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.valuationInfty_algebraMap_const_eq_one {c : F} (hc : c ≠ 0) :
    valuationInfty W (algebraMap F W.toAffine.FunctionField c) = 1 := by sorry
