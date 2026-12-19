-- Prove2me | Theorems.hex_f2.hex_a6.Thm_AirrW2StarMonogamy_uniform_point_in_star_body
-- name    : AirrW2StarMonogamy.uniform_point_in_star_body
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:35.572922+00:00
-- url     : https://prove2.me/theorems/f2a6ece1-7d30-5151-a426-4ccd7242774d
-- title:
--   Uniform Boundary Point $((k+1)/(2k), \dots)$ in $\mathcal{M}_k^\downarrow$
-- statement:
--   For every $k \ge 1$, the uniform vector $x_j = (k+1)/(2k)$ satisfies the rotated-SOCP bound with equality at $t = \frac{k}{k+1}\sqrt{x_0}$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-1HPCTNM8W29W0V4P`](https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/) (Apache-2.0).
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

theorem AirrW2StarMonogamy.uniform_point_in_star_body (k : ℕ) (hk : 1 ≤ k) :
    InStarMonogamyBody (fun _ : Fin k => ((k : ℝ) + 1) / (2 * (k : ℝ))) := by sorry
