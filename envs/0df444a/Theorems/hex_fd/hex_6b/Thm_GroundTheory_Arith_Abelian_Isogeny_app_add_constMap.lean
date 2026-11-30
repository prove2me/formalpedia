-- Prove2me | Theorems.hex_fd.hex_6b.Thm_GroundTheory_Arith_Abelian_Isogeny_app_add_constMap
-- name    : GroundTheory.Arith.Abelian.Isogeny.app_add_constMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:42:27.034239+00:00
-- url     : https://prove2.me/theorems/fd6bd00a-1549-46f0-a544-5861e7895e96
-- title:
--   Isogeny: app add const Map
-- statement:
--   The Isogeny construction uses the app add const Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L189-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L189-L198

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
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.app_add_constMap (φ : Isogeny E E') {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
    {P : (E.baseChange L).toAffine.Point} (hP : IsGenPt E P) (R : E.toAffine.Point)
    (h : IsGenPt E (P + constMap E L R)) :
    φ.app (P + constMap E L R) h = φ.app P hP + constMap E' L (φ.pointMap R) := by sorry
