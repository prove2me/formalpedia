-- Prove2me | Theorems.hex_fa.hex_2d.Thm_AirrW2StarMonogamy_weighted_star_secular_law
-- name    : AirrW2StarMonogamy.weighted_star_secular_law
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:35.582015+00:00
-- url     : https://prove2.me/theorems/fa2d07b2-3d75-507c-8500-0adebaeb2999
-- title:
--   Weighted Star Secular Equation $\sum_j w_j/(2\lambda - w_j) = 1$
-- statement:
--   Warm-up: prove $\lambda^*(w)$ is the unique root $\lambda > \frac{1}{2}\max_j w_j$ of the secular equation.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-1HPCTNM8W29W0V4P`](https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1HPCTNM8W29W0V4P, https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy

open Finset
open AirrW2StarMonogamy

theorem AirrW2StarMonogamy.weighted_star_secular_law (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) :
    (∀ j : Fin k, w j / 2 < lambdaStar w) ∧
    (∑ j : Fin k, w j / (2 * lambdaStar w - w j) = 1) ∧
    (∀ lam : ℝ, (∀ j, w j / 2 < lam) → (∑ j : Fin k, w j / (2 * lam - w j) = 1) → lam = lambdaStar w) := by sorry
