-- Prove2me | Theorems.hex_f9.hex_5a.Thm_O3_Stage3Anchor_smooth_descent_lp
-- name    : O3.Stage3Anchor.smooth_descent_lp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:22.311802+00:00
-- url     : https://prove2.me/theorems/f95a2720-9feb-5304-918a-95b28de6c7e4
-- title:
--   Stage3 Anchor: smooth descent lp
-- statement:
--   Exact source descent lemma with coefficient `L/2`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L121-L145
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L121-L145

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.smooth_descent_lp {d : ℕ} {p q L : ℝ}
    {f : Vec d → ℝ} {grad : Vec d → Vec d}
    (hp : 1 < p) (hpq : p.HolderConjugate q)
    (hgrad : IsCoordinateGradient f grad)
    (hsmooth : IsLpSmooth p q L grad) (x y : Vec d) :
    f y ≤ f x + pairing (grad x) (y - x) +
      (L / 2) * (lpNorm p (y - x)) ^ (2 : ℕ) := by sorry
