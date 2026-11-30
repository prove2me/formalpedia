-- Prove2me | Theorems.hex_ee.hex_07.Thm_GroundTheory_Arith_Abelian_Isogeny_app_genericPoint
-- name    : GroundTheory.Arith.Abelian.Isogeny.app_genericPoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:50:14.648757+00:00
-- url     : https://prove2.me/theorems/ee079e2a-2fae-436d-96e2-bf05ee302a4d
-- title:
--   Isogeny: app generic Point
-- statement:
--   The Isogeny construction uses the app generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L202-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogeny.lean#L202-L205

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

theorem GroundTheory.Arith.Abelian.Isogeny.app_genericPoint (φ : Isogeny E E') (h : IsGenPt E (genericPoint E)) :
    φ.app (genericPoint E) h = φ.1 := by sorry
