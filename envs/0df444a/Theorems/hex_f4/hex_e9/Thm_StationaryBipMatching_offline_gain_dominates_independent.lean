-- Prove2me | Theorems.hex_f4.hex_e9.Thm_StationaryBipMatching_offline_gain_dominates_independent
-- name    : StationaryBipMatching.offline_gain_dominates_independent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:43:12.502871+00:00
-- url     : https://prove2.me/theorems/f4e9f510-3bff-5962-8dcd-66b823f74a94
-- title:
--   Independent-queue comparison for Algorithm 3
-- statement:
--   For an optimal offline LP solution, put $p_{ij}=(x_{ij}/\gamma_j)/(1-e^{-\lambda_i/\mu_i})$. Let $N_i$ be independent Poisson counts with means $R_i=\lambda_i/(\mu_i+\sum_j\gamma_jp_{ij})$. The actual long-run gain of Algorithm 3 satisfies
--   $$\mathrm{Gain}(\mathrm{Algorithm\ 3}(x))\ge\sum_j\gamma_j\,\mathbb E[\mathrm{ALG}(j,N)].$$
--
--   This transfers the independent birth–death chain estimate to the original matching dynamics and time-average objective.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix E.2, p. 44, comparison preceding equation (57); p. 45, stationary reward display after Claim E.1; Section 2.3, pp. 6–7, Lemma 2.4 and Claim 2.6.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem StationaryBipMatching.offline_gain_dominates_independent {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPoffOptimal x) :
    let R := fun i => (M.offRate i / (M.patience i + ∑ l, M.onRate l * M.pOff x i l)).toNNReal
    (∑ j, ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
      ENNReal.ofReal (∏ i, (poissonMeasure (R i)).real {q i}) * M.proposalGain (M.pOff x) j q).toEReal ≤
      M.gain (M.alg3Policy x) := by sorry
