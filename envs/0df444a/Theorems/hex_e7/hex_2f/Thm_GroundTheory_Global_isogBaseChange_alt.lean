-- Prove2me | Theorems.hex_e7.hex_2f.Thm_GroundTheory_Global_isogBaseChange_alt
-- name    : GroundTheory.Global.isogBaseChange_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:08.86832+00:00
-- url     : https://prove2.me/theorems/e72fb332-9f6e-5dab-bdd4-7f71f9391e82
-- title:
--   Global: isog Base Change alt
-- statement:
--   The Global construction uses the isog Base Change alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L282-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L282-L286

import Mathlib
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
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
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] (E : WeierstrassCurve F)
  [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic] [DecidableEq F']

theorem GroundTheory.Global.isogBaseChange_alt (φ : Isogeny E E') :
    (isogBaseChange (F' := F') φ).x = bcEmb (F' := F') E φ.x := by sorry
