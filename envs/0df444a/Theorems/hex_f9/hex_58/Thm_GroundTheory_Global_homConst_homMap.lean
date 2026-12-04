-- Prove2me | Theorems.hex_f9.hex_58.Thm_GroundTheory_Global_homConst_homMap
-- name    : GroundTheory.Global.homConst_homMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:48.211478+00:00
-- url     : https://prove2.me/theorems/f95829d7-804f-5229-a807-eb200fdaef19
-- title:
--   Global: hom Const hom Map
-- statement:
--   The Global construction uses the hom Const hom Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L92-L96

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
open GroundTheory GroundTheory.Global
universe u
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F'] (σ : F →+* F') {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]

theorem GroundTheory.Global.homConst_homMap (Q : isogHom E E') :
    homConst (E.map σ) (E'.map σ) (homMap σ Q) = σ (homConst E E' Q) := by sorry
