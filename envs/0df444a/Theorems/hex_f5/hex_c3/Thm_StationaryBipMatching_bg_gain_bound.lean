-- Prove2me | Theorems.hex_f5.hex_c3.Thm_StationaryBipMatching_bg_gain_bound
-- name    : StationaryBipMatching.bg_gain_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:55.387514+00:00
-- url     : https://prove2.me/theorems/f5c39f37-7f22-51c1-a4af-e79693d933f1
-- title:
--   Balanced Greedy beats $1-1/e$ on VWHC instances (Proposition 3.7)
-- statement:
--   There is a constant $\zeta > 0$ such that the following holds for every boost function $b$ (continuous and strictly increasing on $[0,\infty)$ with $b(0) = 0$). There is a continuous function $f \ge 0$ with $f(0) = 0$ such that, for all $0 < \varepsilon < 1/10$ and $\varepsilon' > 0$ with $b(\varepsilon') = 2\varepsilon$, every market $M$, and every optimal (TLPon) solution $x$ that is $\varepsilon$-VWHC,
--   $$\mathrm{Gain}(\mathrm{BG}_{x,\varepsilon,\varepsilon'}) \ge (1 - f(\varepsilon))\Big(1 - \frac1e + \zeta\Big)\,\mathrm{OPT}_{\mathrm{on}}.$$
--   Here $\mathrm{BG}_{x,\varepsilon,\varepsilon'}$ is Balanced Greedy (Algorithm 2) on the edges kept by Instance Transformation.
--
--   This is Proposition 3.7, stated for the explicit Balanced Greedy rule rather than for an arbitrary program.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Proposition 3.7 (p. 12), Section 3.2

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Balanced Greedy beats `1 − 1/e` on ε-VWHC instances (Proposition 3.7 for the explicit rule
`bgRule`). -/
theorem bg_gain_bound : ∃ ζ : ℝ, 0 < ζ ∧ ∀ b : ℝ → ℝ, IsBoost b →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ ε, 0 ≤ f ε) ∧ f 0 = 0 ∧
    ∀ ε ε' : ℝ, 0 < ε → ε < 1 / 10 → 0 < ε' → b ε' = 2 * ε →
      ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k),
        M.IsTLPonOptimal x → M.IsVWHC x ε ε' →
        M.gain (rulePolicy M (M.bgRule x ε ε')) ≥
          (((1 - f ε) * (1 - 1 / Real.exp 1 + ζ) : ℝ) : EReal) * M.optOn := by sorry

end StationaryBipMatching
