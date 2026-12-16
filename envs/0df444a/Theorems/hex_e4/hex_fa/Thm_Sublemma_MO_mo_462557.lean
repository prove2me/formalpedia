-- Prove2me | Theorems.hex_e4.hex_fa.Thm_Sublemma_MO_mo_462557
-- name    : Sublemma.MO.mo_462557
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:05.17549+00:00
-- url     : https://prove2.me/theorems/e4fac282-221d-5bc4-ae15-6afc06cfc49a
-- title:
--   A closed six-segment path through the cube vertices
-- statement:
--   Construct a closed polygonal path in $\mathbb Q^3$ with six nondegenerate segments, no two having the same unordered endpoints, that passes through all eight vertices of $\{0,1\}^3$.
-- source:
--   https://mathoverflow.net/questions/462557

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

abbrev Point := ℚ × ℚ × ℚ

def pointOn (v : Fin 7 → Point) (i : Fin 6) (t : ℚ) : Point :=
  let a := v i.castSucc
  let b := v i.succ
  (a.1 + t*(b.1-a.1), a.2.1 + t*(b.2.1-a.2.1), a.2.2 + t*(b.2.2-a.2.2))

namespace Sublemma.MO
theorem mo_462557 : ∃ v : Fin 7 → Point,
    v 0 = v 6 ∧
    (∀ i : Fin 6, v i.castSucc ≠ v i.succ) ∧
    (∀ i j : Fin 6, i ≠ j →
      ¬ ((v i.castSucc = v j.castSucc ∧ v i.succ = v j.succ) ∨
         (v i.castSucc = v j.succ ∧ v i.succ = v j.castSucc))) ∧
    (∀ x y z : Fin 2, ∃ i : Fin 6, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      pointOn v i t = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ))) := by sorry
end Sublemma.MO
