-- Prove2me | Theorems.hex_ea.hex_df.Thm_Sublemma_MO_mo_402575
-- name    : Sublemma.MO.mo_402575
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:11.643004+00:00
-- url     : https://prove2.me/theorems/eadf9e47-7518-54ae-b3b4-2311fda6196a
-- title:
--   Sum of the entries of a two-by-two inverse
-- statement:
--   For $0\le r<1$, let the $2\times2$ matrix $K$ have diagonal entries $1$ and off-diagonal entries $r$. Let $J$ have diagonal entries $1/(1-r^2)$ and off-diagonal entries $-r/(1-r^2)$. Prove $KJ=I_2$ and $\sum_{i,j}J_{ij}=2/(1+r)\le2$.
-- source:
--   https://mathoverflow.net/questions/402575

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Matrix

namespace Sublemma.MO
theorem mo_402575 : ∀ r : ℝ, 0 ≤ r → r < 1 →
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1,r; r,1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1/(1-r^2),-r/(1-r^2); -r/(1-r^2),1/(1-r^2)]
  K*J = 1 ∧ (∑ i, ∑ j, J i j) = 2/(1+r) ∧ (∑ i, ∑ j, J i j) ≤ 2 := by sorry
end Sublemma.MO
