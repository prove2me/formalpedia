-- Prove2me | Theorems.hex_db.hex_82.Thm_ThreeSumFuture_fixed_profile_weighted_cache_floor
-- name    : ThreeSumFuture.fixed_profile_weighted_cache_floor
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T09:59:51.10312+00:00
-- url     : https://prove2.me/theorems/db82a2db-488d-590b-af62-8798789ef463
-- title:
--   An explicit two-term obstruction at Wang's ternary 3SUM profile
-- statement:
--   Fix the exact ternary distribution $\pi=(812055907769638,158651094452268,29292997778094)/10^{15}$ used in Wang's weighted-cache 3SUM solver. Let $H=-\sum_j\pi_j\log\pi_j$ and $G=\sum_j\pi_j\log(j+1)$, with natural logarithms. Allow arbitrary real costs $c_j$ on the query digits, arbitrary real costs $d_r$ on the predecessor digits, a real threshold $\tau$, and nonnegative multipliers $u,v$. Define
--   $$B=\log\sum_r e^{-ud_r}+u\tau,\quad Q=\sum_j\pi_j\log\sum_{r\le j} e^{-v(c_j-d_r)}+v\bigl(\sum_j\pi_jc_j-\tau\bigr).$$
--   Uniformly over all these choices,
--   $$\max\!\left\{\frac{2B}{H},\frac{2H-G+2Q}{H}\right\}\;\ge\;1.9202794081847.$$
--   The two terms alone exclude the mission target $1.920279408184$ at this profile. The quantifier over profiles in the full optimization problem requires a further argument.
-- source:
--   Jionghan Wang introduced the weighted-cache ledger and the explicit profile in https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/PROOF.md. The explicit dyadic witness, sharper fixed-profile lower bound, two independent cost vectors, and self-contained proof are contributions to the Prove2Me 3SUM mission.

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

open scoped BigOperators

theorem ThreeSumFuture.fixed_profile_weighted_cache_floor (ci co : Fin 3 → ℝ) (τ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let π : Fin 3 → ℝ := fun i => ((![(406027953884819/500000000000000), (39662773613067/250000000000000), (14646498889047/500000000000000)] : Fin 3 → ℚ) i : ℝ)
    let h := ∑ i, Real.negMulLog (π i)
    let g := ∑ i : Fin 3, π i * Real.log (i.val+1)
    let b := Real.log (∑ r, Real.exp (-u*co r)) + u*τ
    let q := (∑ i, π i*Real.log (∑ r ∈ Finset.univ.filter (fun r : Fin 3 => r ≤ i),
      Real.exp (-v*(ci i-co r)))) + v*((∑ i, π i*ci i)-τ)
    (19202794081847/10000000000000 : ℝ) ≤ max (2*b/h) ((2*h-g+2*q)/h) := by sorry
