-- Prove2me | Theorems.hex_f1.hex_83.Thm_StationaryBipMatching_offline_independent_tail_improvement
-- name    : StationaryBipMatching.offline_independent_tail_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:42:25.014862+00:00
-- url     : https://prove2.me/theorems/f1836019-dcc2-5f45-81fb-344ccbf77168
-- title:
--   Uniform improvement for the independent-queue reward tail of Algorithm 3
-- statement:
--   There is a universal $\eta>0$ with the following property. Fix a feasible offline LP solution, an online type $j$, and a subset $H$ of offline types. Put $t_i=\lambda_i/\mu_i$, $u_i=1-e^{-t_i}$, and take independent Poisson counts $N_i$ of means $R_i\ge t_i u_i/(u_i+t_i)$. With Algorithm 3's proposal probabilities,
--   $$\mathbb E\min\!\left(1,\sum_{i\in H}p_{ij}N_i\right)\ge (1-1/\sqrt e+\eta)\sum_{i\in H}x_{ij}/\gamma_j.$$
--
--   For a reward threshold $w$, take $H=\{i:r_{ij}\ge w\}$. The estimate then integrates to the sharpened typewise reward bound. The source uses the threshold only through this subset and LP subset constraints.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix E.2, pp. 44–45, equations (57)–(59); Appendix E.3, pp. 45–47, Observations E.2–E.5 and their combination.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.offline_independent_tail_improvement  : ∃ η : ℝ, 0 < η ∧ ∀ {m k : ℕ} (M : Market m k) (x : LPSol m k),
    M.offFeasible x → ∀ (j : Fin k) (H : Finset (Fin m)) (R : Fin m → ℝ≥0),
    (∀ i, let t := M.offRate i / M.patience i
          let u := 1 - Real.exp (-t)
          t*u/(u+t) ≤ R i) →
    (1-1/Real.sqrt (Real.exp 1)+η) * ((∑ i ∈ H, x.edge i j)/M.onRate j) ≤
      ∫ n : Fin m → ℕ, min 1 (∑ i ∈ H, M.pOff x i j * (n i : ℝ)) ∂(Measure.pi fun i => poissonMeasure (R i)) := by sorry
