-- Prove2me | Theorems.hex_f3.hex_21.Thm_Helfgott_numerics_goal_book_to_level_gamma
-- name    : Helfgott.numerics_goal_book_to_level_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T02:34:02.909466+00:00
-- url     : https://prove2.me/theorems/f3219f67-c2e6-5f07-a638-3bdfd8267e68
-- title:
--   [gamma] Book-level witness implies the bound at the explicit truncation level
-- statement:
--   True-gamma gamma-safe mirror of Helfgott.numerics_goal_book_to_level. ## From a book-level witness to the explicit truncation level
--
--   The book-level certificate supplies a witness `w` with `Mexprbook x w ≤ 1.007` and `2w ≤ (2√(x/784))^{0.6}`. Since `r2book x = ⌊(2√(x/784))^{0.6}/2⌋`, this gives `w ≤ r2book x`. On the admissible range the assembly functional is antitone in the truncation level: increasing the level by one changes `Mexprbook` by `(ĝ(x/49,n+1) − ĝ(x/49,n))(σ − L(n)σ/D) ≤ 0`, because `ĝ` decreases in its second argument and `L(n) ≤ D(x)`. Hence `Mexprbook x (r2book x) ≤ Mexprbook x w ≤ 1.007`.
-- source:
--   True-gamma mirror of Helfgott.numerics_goal_book_to_level; calr3/ternary-goldbach MinorArcs/MinorTotal.lean, NumericsGoal; the monotonicity of Mexpr in the truncation level.

import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c0.hex_06.Def_Helfgott_MinorTotalLevel
import Definitions.hex_0f.hex_eb.Def_Helfgott_NumericsGoalBookGamma
import Mathlib

namespace Helfgott

theorem numerics_goal_book_to_level_gamma (x : ℝ) (hx : (49 : ℝ)*10^25 ≤ x)
    (hg : NumericsGoalBook x) :
    Mexprbook x (r2book x) ≤ (1007 / 1000 : ℝ) := by sorry

end Helfgott
