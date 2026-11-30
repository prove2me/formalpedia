-- Prove2me | Theorems.hex_e3.hex_7f.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_mul_le
-- name    : GroundTheory.Arith.Abelian.valuationInfty_const_mul_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:51:28.943494+00:00
-- url     : https://prove2.me/theorems/e37f45d1-8bc0-5e4a-8cd1-f9a7e250edda
-- title:
--   Abelian: valuation Infty const mul le
-- statement:
--   The Abelian construction uses the valuation Infty const mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L194-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L194-L198

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.valuationInfty_const_mul_le (c : F) {t : W.toAffine.FunctionField} {g : ℤᵐ⁰}
    (ht : valuationInfty W t ≤ g) : valuationInfty W (ι c * t) ≤ g := by sorry
