-- Prove2me | solution 1 for AscentCostLaw.restart_dominates_dfs
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T17:46:09.101571+00:00
-- url     : https://prove2.me/submissions/b5c10363-123d-459b-94be-9ee81c8e2141

-- Sol generated from Novelty/AscentCostLaw.lean
import Mathlib
import Definitions.hex_1b.hex_11.Def_Novelty_AscentCostLaw
import Theorems.hex_af.hex_c2.Thm_AscentCostLaw_dfsCost_ge
import Theorems.hex_2c.hex_63.Thm_AscentCostLaw_failWeight_pos
import Theorems.hex_0b.hex_0f.Thm_AscentCostLaw_restartCost_pos
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aristotle (Harmonic)
-/

/-!
# Ascent-cost laws: exact economics of a branch oracle under end-verification semantics

A search agent must climb a ternary decision tree of height `h`.  At every level it consults a
*branch oracle* which names the correct child with probability `α`.  Verification happens only at
the leaf (end-verification-only semantics): a wrong turn is discovered only after the whole wrong
subtree has been exhausted.  Two schedules are priced exactly here.

* **DFS with backtracking.**  Entering level `j` costs one visit; with the level failure weight
  `K = (1 - α)(2 - α)` the agent additionally burns a complete wrong ternary subtree of
  `(3 ^ j - 1) / 2` nodes.  Summing the levels gives the closed law
  `E_dfs(h) = h (1 - K/2) + K (3 ^ (h+1) - 3) / 4` (`dfsCost_eq_dfsCostRec`).
* **Restart from root.**  A full descent succeeds with probability `α ^ h`; failures are detected
  only at the leaf, so each attempt costs `h` visits and the number of attempts is geometric.  Its
  mean is exactly `E_restart(h) = h α ^ (-h)` (`restartCost_eq_expected_work`).

The formal findings, each a theorem below.

* **Effective branching is refuted.**  For *every* `α < 1` the DFS law has growth ratio exactly
  `3` in the limit (`dfs_growth_ratio_tendsto_three`); oracle accuracy enters only through the
  prefactor `3K/4` (`dfsCost_div_pow_tendsto`).  There is no "effective branching factor" below
  `3`.
* **The α = 1/3 dominance boundary.**  Restart beats DFS by an unbounded factor exactly when
  `α > 1/3` (`restart_dominates_dfs`), and loses by an unbounded factor when `α < 1/3`
  (`dfs_dominates_restart`).  This is the exact form of the empirical "restart dominates in 99%
  of cells".
* **Beam (exhaustive level sweep) never wins** — `dfsCost_le_beamCost`, for every `α ∈ [0,1]`.
* **The master hint law is refuted.**  The class-hint law of the earlier ledger saturates at a
  cap `1/θ = 3`; the branch-hint speedup `(3α) ^ h` is unbounded for every `α > 1/3`
  (`hintSpeedup_unbounded`), so no constant cap can hold.  Sequential hints compound
  geometrically (`restartCost_add`, `successProb_add`).
* **Exponential → polynomial phase transition at α = 1**: `restartCost 1 h = h` while for `α < 1`
  the cost per unit depth diverges (`restartCost_div_depth_atTop`).
* **Breakeven against a fixed exact-solver budget** is a genuine threshold: cost is strictly
  decreasing in `α` (`restartCost_strictAnti`), and an explicit critical accuracy
  `α* = ((1+c) h / F) ^ (1/h)` separates win from loss (`breakeven_threshold`).

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): oracle accuracy buys a smaller *base*, i.e. an effective branching
factor `b(α) < 3`, so that a modest `α` already converts exponential ascent into a cheap climb.

Experiment (Experimenter): the closed law was evaluated numerically (see
`ComputationalEvidence.md`).  With `K = (1-α)(2-α)`: at `α = 0.9`, `K = 0.11`,
`E_dfs(10) = 10·0.945 + 0.11·(3^11-3)/4 = 4880.91`, while the predicted leading term
`3^10 · 3K/4 = 4871.54` — the ratio `E(h+1)/E(h)` is `2.99636` at `h = 10` and `2.99994` at
`h = 14`, i.e. pinned at `3`.  At `α = 0.99` the same ratio is `2.99434` at `h = 12`.  Restart:
`E_restart(10) = 10·0.9^{-10} = 28.68`, more than two orders below DFS; at `α = 0.3 < 1/3`,
`E_restart(10) = 1.69·10^6` against `E_dfs(10) = 5.27·10^4`, so DFS wins — the boundary is at
`3α = 1` exactly, as the two dominance theorems below assert.

Analysis (Analyst): the DFS law is a geometric sum whose top term `K 3^{h+1}/4` dwarfs the linear
term; accuracy scales that prefactor to `0` continuously as `α → 1` but never touches the base.
The restart law is the one that changes base, from `3` to `1/α`, which is why the crossover sits
at `α = 1/3` and why the empirical speedup diverges instead of saturating at the class-hint cap.

Critique (Critic): `restartCost` is only meaningful for `α > 0`, so every comparison theorem
carries `0 < α`; `dfsCost` bounds require `α ∈ [0,1]` to keep `K ∈ [0,2]` and `1 - K/2 ≥ 0`,
which is stated as `failWeight_nonneg` / `failWeight_le_two` rather than assumed silently.  The
`α = 1` case of the geometric expectation is degenerate (`1 - α ^ h = 0`) and is proved
separately inside `tsum_geometric_trials`.
-/

open AscentCostLaw

open Filter Topology

/-! ### The two cost laws -/








/-! ### Elementary properties of the failure weight -/




/-! ### Law 1: the exact DFS backtracking cost -/


/-! ### Law 2: the exact restart-from-root cost -/





/-! ### Effective branching is refuted: the base stays pinned at 3 -/



/-! ### The α = 1/3 dominance boundary -/






/-! ### Beam never wins -/



/-! ### Boundary calibration of the DFS law -/



/-! ### The master hint law is refuted -/





/-! ### Exponential → polynomial phase transition at α = 1 -/



/-! ### Breakeven against a fixed exact-solver budget -/




open AscentCostLaw in
theorem solution{α : ℝ} (hlow : 1/3 < α) (h1 : α < 1) :
    Filter.Tendsto (fun h : ℕ => restartCost α h / dfsCost α h) Filter.atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hK : 0 < failWeight α := failWeight_pos h1
  have hr1 : 1 / (3 * α) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hr0 : (0 : ℝ) ≤ 1 / (3 * α) := by positivity
  have hg : Filter.Tendsto (fun h : ℕ => (4 / failWeight α) * ((h : ℝ) * (1 / (3 * α)) ^ h)) Filter.atTop
      (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul (4 / failWeight α)
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have hd : 0 < dfsCost α h :=
      lt_of_lt_of_le (by positivity) (dfsCost_ge hα0.le h1.le hh)
    exact div_nonneg (restartCost_pos hα0 hh).le hd.le
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have hdge : failWeight α / 4 * (3 : ℝ) ^ h ≤ dfsCost α h := dfsCost_ge hα0.le h1.le hh
    have hpos : (0 : ℝ) < failWeight α / 4 * (3 : ℝ) ^ h := by positivity
    have hstep : restartCost α h / dfsCost α h
        ≤ restartCost α h / (failWeight α / 4 * (3 : ℝ) ^ h) :=
      div_le_div_of_nonneg_left (restartCost_pos hα0 hh).le hpos hdge
    have heq : restartCost α h / (failWeight α / 4 * (3 : ℝ) ^ h)
        = (4 / failWeight α) * ((h : ℝ) * (1 / (3 * α)) ^ h) := by
      have hαh : (α : ℝ) ^ h ≠ 0 := (pow_pos hα0 h).ne'
      have h3 : ((3 : ℝ) ^ h) ≠ 0 := by positivity
      unfold restartCost
      rw [div_pow, one_pow, mul_pow]
      field_simp
    linarith [hstep, heq.le, heq.ge]
