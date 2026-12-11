-- Prove2me | Theorems.hex_ee.hex_0f.Thm_Ilic2026_limit_function
-- name    : Ilic2026.limit_function
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:03:09.58659+00:00
-- url     : https://prove2.me/theorems/ee0f210e-746e-5d2d-a49f-993acfe59625
-- title:
--   Remark 3.4(b): the limit function $\frac{c^2+c+1}{2(c+1)(2c+1)}$
-- statement:
--   Let $g(c)=\frac{c^2+c+1}{2(c+1)(2c+1)}$. Then $g(3)=13/56$; for $c>0$, $g(c)<1/4$ iff $c>1$; $g(c)\ge\sqrt3-3/2$ for $c>0$; and $g(1+\sqrt3)=\sqrt3-3/2$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Remark 3.4(b)

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem limit_function :
    let g : ℝ → ℝ := fun c => (c ^ 2 + c + 1) / (2 * (c + 1) * (2 * c + 1))
    g 3 = 13 / 56 ∧ (∀ c : ℝ, 0 < c → (g c < 1 / 4 ↔ 1 < c)) ∧
    (∀ c : ℝ, 0 < c → Real.sqrt 3 - 3 / 2 ≤ g c) ∧ g (1 + Real.sqrt 3) = Real.sqrt 3 - 3 / 2 := by sorry

end Ilic2026
