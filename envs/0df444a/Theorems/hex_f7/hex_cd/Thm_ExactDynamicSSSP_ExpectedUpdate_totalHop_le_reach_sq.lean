-- Prove2me | Theorems.hex_f7.hex_cd.Thm_ExactDynamicSSSP_ExpectedUpdate_totalHop_le_reach_sq
-- name    : ExactDynamicSSSP.ExpectedUpdate.totalHop_le_reach_sq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:31:10.49993+00:00
-- url     : https://prove2.me/theorems/f7cdf4a3-554d-541a-a625-c4bbcda6ea24
-- title:
--   $A_j\le\mathbb E_jR^2$ (eq. (13))
-- statement:
--   Let $R$ be the number of vertices reachable from $s$ (including $s$) and $H_x$ the hop count of the certified shortest path to $x$ ($0$ if $x$ is unreachable).
--
--   **Claim.** For every $n$, $C$, $s$ and $j$,
--
--   $$A_j=\mathbb E_j\sum_xH_x\le\mathbb E_jR^2.$$
--
--   Pointwise, a certified shortest path is simple and stays inside the reachable set, so $H_x\le R-1$ for each of the at most $R$ reachable vertices, i.e. $\sum_xH_x\le R(R-1)\le R^2$. This permits bounds uniform as $j/n$ approaches one (Lemma 6.6, Theorem 6.2).
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, eq. (13), p. 10

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Eq. (13): every simple shortest path stays inside the set reachable from `s`, so
`Σ_x H_x ≤ R²` pointwise, hence `A_j ≤ 𝔼_j R²`. -/
theorem totalHop_le_reach_sq {n : ℕ} (C : ℝ) (s : Fin n) (j : ℕ) :
    totalHop n C s j ≤ ∫⁻ g, ((reachCount s g : ℝ≥0∞)) ^ 2 ∂(gnm n C j) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
