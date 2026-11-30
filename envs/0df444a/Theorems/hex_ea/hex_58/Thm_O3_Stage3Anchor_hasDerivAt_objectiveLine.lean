-- Prove2me | Theorems.hex_ea.hex_58.Thm_O3_Stage3Anchor_hasDerivAt_objectiveLine
-- name    : O3.Stage3Anchor.hasDerivAt_objectiveLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:56.573617+00:00
-- url     : https://prove2.me/theorems/ea58b5fa-5f85-42ba-8831-1872c1507efb
-- title:
--   Stage3 Anchor: has Deriv At objective Line
-- statement:
--   The Stage3 Anchor construction uses the has Deriv At objective Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L21-L39
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L21-L39

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.hasDerivAt_objectiveLine {d : ℕ} {f : Vec d → ℝ}
    {grad : Vec d → Vec d} (hgrad : IsCoordinateGradient f grad)
    (x y : Vec d) (t : ℝ) :
    HasDerivAt (objectiveLine f x y)
      (pairing (grad (AffineMap.lineMap x y t)) (y - x)) t := by sorry
