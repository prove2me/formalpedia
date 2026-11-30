-- Prove2me | Theorems.hex_de.hex_06.Thm_GroundTheory_Arith_Abelian_isogOfHom_val
-- name    : GroundTheory.Arith.Abelian.isogOfHom_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:31.998047+00:00
-- url     : https://prove2.me/theorems/de06ba88-faaa-5435-a170-11c9e1cac1cc
-- title:
--   Abelian: isog Of Hom val
-- statement:
--   The Abelian construction uses the isog Of Hom val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L262-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L262-L262

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]

theorem GroundTheory.Arith.Abelian.isogOfHom_val (Q : isogHom E E') (hQ : Q ≠ 0) : (isogOfHom Q hQ).1 = Q.1 := by sorry
