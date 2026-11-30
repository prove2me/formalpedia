-- Prove2me | solution 1 for AscentCostLaw.breakeven_threshold
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T17:40:08.543101+00:00
-- url     : https://prove2.me/submissions/1a87b6f1-d12f-4402-b66e-d93d4cf91717

-- Sol generated from Novelty/AscentCostLaw.lean
import Mathlib
import Definitions.hex_1b.hex_11.Def_Novelty_AscentCostLaw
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
theorem solution{c F : ℝ} (hc : 0 ≤ c) {h : ℕ} (hh : 1 ≤ h)
    (hwin : (1 + c) * h < F) :
    ∃ αstar : ℝ, 0 < αstar ∧ αstar < 1 ∧
      ∀ α : ℝ, αstar < α → α ≤ 1 → (1 + c) * restartCost α h < F := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hcpos : (0 : ℝ) < 1 + c := by linarith
  have hnum : (0 : ℝ) < (1 + c) * h := by positivity
  have hF : 0 < F := lt_trans hnum hwin
  set t : ℝ := (1 + c) * h / F with ht
  have ht0 : 0 < t := div_pos hnum hF
  have ht1 : t < 1 := by rw [ht, div_lt_one hF]; exact hwin
  refine ⟨t ^ ((h : ℝ)⁻¹), Real.rpow_pos_of_pos ht0 _,
    Real.rpow_lt_one ht0.le ht1 (by positivity), ?_⟩
  intro α hα _
  have hαpos : 0 < α := lt_trans (Real.rpow_pos_of_pos ht0 _) hα
  have hpow : t < α ^ h := by
    have hstep : (t ^ ((h : ℝ)⁻¹)) ^ h < α ^ h :=
      pow_lt_pow_left₀ hα (Real.rpow_nonneg ht0.le _) (by omega)
    have hid : (t ^ ((h : ℝ)⁻¹)) ^ h = t := by
      rw [← Real.rpow_natCast (t ^ ((h : ℝ)⁻¹)) h, ← Real.rpow_mul ht0.le,
        inv_mul_cancel₀ (ne_of_gt hhpos), Real.rpow_one]
    rwa [hid] at hstep
  have hlt : (1 + c) * restartCost α h < (1 + c) * ((h : ℝ) / t) := by
    refine mul_lt_mul_of_pos_left ?_ hcpos
    unfold restartCost
    exact div_lt_div_of_pos_left hhpos ht0 hpow
  have heq : (1 + c) * ((h : ℝ) / t) = F := by
    rw [ht]
    field_simp
  rwa [heq] at hlt
