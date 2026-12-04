-- Prove2me | Theorems.hex_f2.hex_f5.Thm_GroundTheory_Global_homConstSet_le_mul
-- name    : GroundTheory.Global.homConstSet_le_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:13:22.934034+00:00
-- url     : https://prove2.me/theorems/f2f5784f-21d2-570c-a6eb-80376c7f6fd6
-- title:
--   Global: hom Const Set le mul
-- statement:
--   The Global construction uses the hom Const Set le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityHom.lean#L174-L179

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
open Elliptic
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F']
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.homConstSet_le_mul {E₁ E₁' : WeierstrassCurve F} [E₁.IsElliptic] [E₁'.IsElliptic]
    (Q : isogHom E₁ E) (R : isogHom E' E₁') {z : F} (hz : z ∈ homConstSet E E') :
    homConst E' E₁' R * z * homConst E₁ E Q ∈ homConstSet E₁ E₁' := by sorry
