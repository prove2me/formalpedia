-- Prove2me | Theorems.hex_fe.hex_d9.Thm_GroundTheory_Arith_Abelian_Isogeny_app_comp
-- name    : GroundTheory.Arith.Abelian.Isogeny.app_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:16:08.76262+00:00
-- url     : https://prove2.me/theorems/fed98a36-d9e6-5c1f-aebe-1db37fad84a4
-- title:
--   Isogeny: app comp
-- statement:
--   The Isogeny construction uses the app comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L236-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L236-L241

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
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
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.app_comp (ψ : Isogeny E' E'') (φ : Isogeny E E') {L : Type*} [Field L] [Algebra F L]
    [DecidableEq L] (P : (E.baseChange L).toAffine.Point) (hP : IsGenPt E P) :
    (ψ.comp φ).app P hP = ψ.app (φ.app P hP) (φ.isGenPt_app P hP) := by sorry
