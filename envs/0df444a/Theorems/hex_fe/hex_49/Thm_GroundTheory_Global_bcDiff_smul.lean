-- Prove2me | Theorems.hex_fe.hex_49.Thm_GroundTheory_Global_bcDiff_smul
-- name    : GroundTheory.Global.bcDiff_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:14.710167+00:00
-- url     : https://prove2.me/theorems/fe492f32-9891-57f9-b809-cde297dfca9f
-- title:
--   Global: bc Diff smul
-- statement:
--   The Global construction uses the bc Diff smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L175-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L175-L183

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
omit [E.IsElliptic]

theorem GroundTheory.Global.bcDiff_smul (a : E.toAffine.FunctionField) (η : Ω[E.toAffine.FunctionField⁄F]) :
    bcDiff (F' := F') E (a • η) = bcEmb (F' := F') E a • bcDiff E η := by sorry
