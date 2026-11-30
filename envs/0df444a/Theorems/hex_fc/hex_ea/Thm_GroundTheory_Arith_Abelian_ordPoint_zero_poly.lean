-- Prove2me | Theorems.hex_fc.hex_ea.Thm_GroundTheory_Arith_Abelian_ordPoint_zero_poly
-- name    : GroundTheory.Arith.Abelian.ordPoint_zero_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:34.784489+00:00
-- url     : https://prove2.me/theorems/fcea9ea5-861a-5fde-8841-a027501fa48c
-- title:
--   Abelian: ord Point zero poly
-- statement:
--   The Abelian construction uses the ord Point zero poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L29-L38

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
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
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)

theorem GroundTheory.Arith.Abelian.ordPoint_zero_poly {p : F[X]} (hp : p ≠ 0) :
    ordPoint E 0 (algebraMap F[X] E.toAffine.FunctionField p) = -2 * (p.natDegree : ℤ) := by sorry
