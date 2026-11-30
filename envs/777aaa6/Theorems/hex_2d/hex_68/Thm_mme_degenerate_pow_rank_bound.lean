-- Prove2me | Theorems.hex_2d.hex_68.Thm_mme_degenerate_pow_rank_bound
-- name    : mme_degenerate_pow_rank_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-05-28T20:40:40.765255+00:00
-- url     : https://prove2.me/theorems/2d68dd1a-d326-46f6-a62d-ad6bb4bdc288
-- statement:
--   **Border rank gives subexponential rank growth.** If `X` degenerates from $I_r$ (border rank $\le r$), the rank of its Kronecker powers obeys $\mathrm{rank}(X^{\otimes(n+1)})\le r^{n+1}\cdot C(n+1)$ for a subexponential factor $C$ with $C\ge1$ and $C(n+1)^{1/(n+1)}\to1$ (concretely $C(m)=(mh+1)^d$ from the order-$h$ degeneration truncation).
-- source:
--   https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonZu_Final_Draft_Oct2023.pdf

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_ee.hex_0d.Def_mme_degeneration
import Definitions.hex_ed.hex_a9.Def_mme_tensor_rank
open MME Filter Topology
universe u

theorem mme_degenerate_pow_rank_bound {K : Type u} [Field K] {d : ℕ}
    {X : TensorObj K d} {r : ℕ} (h : Degenerates X (TensorObj.diagObj K d r)) :
    ∃ C : ℕ → ℝ, (∀ n, (1 : ℝ) ≤ C n) ∧
      Filter.Tendsto (fun n => (C (n + 1)) ^ ((1 : ℝ) / (n + 1))) Filter.atTop (nhds 1) ∧
      ∀ n, (tensorRankObj (TensorObj.kronPow X (n + 1)) : ℝ) ≤ (r : ℝ) ^ (n + 1) * C (n + 1) := by sorry
