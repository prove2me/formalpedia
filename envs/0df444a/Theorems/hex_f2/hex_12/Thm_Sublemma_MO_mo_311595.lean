-- Prove2me | Theorems.hex_f2.hex_12.Thm_Sublemma_MO_mo_311595
-- name    : Sublemma.MO.mo_311595
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:26.250798+00:00
-- url     : https://prove2.me/theorems/f2125705-cc7d-5852-9538-30c746fc9f7e
-- title:
--   The explicit 2x2 example in an SDP conjecture
-- statement:
--   # The explicit 2x2 example in an SDP conjecture
--
--   Source: https://mathoverflow.net/questions/311595
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   The question conjectures that for a Hurwitz `A ∈ ℝ^{n×n}` with `trace A = -1`, the minimum of
--   `trace (A X)` over `X ⪰ 0`, `A X + X Aᵀ ⪯ 0`, `X - I/2 ⪯ 0` equals `-1/2`. As a `2 × 2` example it
--   takes `A = [[-1, (√3+2)/2], [(√3-2)/2, 0]]` (trace `-1`, a double eigenvalue `-1/2`) and
--   `X = diag(1/2, -(√3-2)/(2(√3+2)))`, and says "it is easy to see that both constraints are satisfied
--   and `trace (A X) = -1/2`".
--
--   What is formalized: for this `A` and `X`: `trace A = -1`, the characteristic polynomial of `A` is
--   `(T + 1/2)^2` (so both eigenvalues are `-1/2`), `X` is positive semidefinite,
--   `-(A X + X Aᵀ)` is positive semidefinite, `I/2 - X` is positive semidefinite, and
--   `trace (A X) = -1/2`.
--   What is NOT formalized: the conjecture itself (that `-1/2` is the minimum for all Hurwitz `A`,
--   all `n`), nor the numerical verification for `n = 2..10`.
-- source:
--   https://mathoverflow.net/questions/311595

import Mathlib
import Definitions.hex_b6.hex_e6.Def_Sublemma_Rem_mo_311595

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_311595 :
    A.trace = -1 ∧ A.charpoly = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 ∧
    X.PosSemidef ∧ (-(A * X + X * A.transpose)).PosSemidef ∧
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X).PosSemidef ∧
    (A * X).trace = -1 / 2 := by sorry
end Sublemma.MO
