-- Prove2me | solution 1 for Probability.PortfolioRegret.spread_dialValue
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T06:04:38.776668+00:00
-- url     : https://prove2.me/submissions/082bb3ff-e3b7-45b2-a568-19f8dac5b850

-- Sol generated from Probability/PortfolioEpsInvisible.lean
import Mathlib
import Definitions.hex_f8.hex_47.Def_Probability_PortfolioDialEdge
import Definitions.hex_8e.hex_3d.Def_Probability_PortfolioEpsInvisible
import Definitions.hex_91.hex_ee.Def_Probability_PortfolioRegretCore
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Quantitative (ε-)invisibility: stability of the no-dial-edge theorem

`Probability.PortfolioRegretCore` proves that an *exactly* invisible observation
is worthless for scheduling: the optimal dial is the do-nothing dial.  Exact
invisibility is a knife-edge hypothesis, and no measurement can ever certify it.
This file replaces it by a measurable one.

An observation is **ε-invisible** for the portfolio when, on every fiber, the
(unnormalised) conditional cost of every member differs from its global
conditional mean `m s` by at most `ε` times the mass of the fiber:

`|fiberVal o s - fiberMass o * m s| ≤ ε * fiberMass o`.

Main results:

* `bestConstant_le_of_epsInvisible` — the best static member costs at most
  `min m + ε`;
* `dialValue_ge_of_epsInvisible` — the *optimal* observation-measurable rule
  costs at least `min m - ε`;
* `eps_invisible_gap_le` — hence `bestConstant - dialValue ≤ 2 * ε`: a small
  measured dial gain is a certificate of near-invisibility, and conversely
  near-invisibility caps the achievable gain.  This is the conjectured
  stability statement of the previous cycle (`FUTURE_DIRECTIONS.md`, direction 1);
* `eps_invisible_policy_ge` — the approximate no-dial-edge inequality for an
  arbitrary rule, degenerating to `no_dial_edge` at `ε = 0`;
* **sharpness**: the explicit "anti-diagonal" portfolios `spreadCost n`
  (`n+1` members, `n+1` fibers, uniform weights, cost `-1` on the diagonal and
  `+1` off it) are `1`-invisible with gap exactly `2 n / (n+1)`
  (`spread_gap`), so the constant `2` cannot be lowered
  (`eps_invisible_two_sharp`), while a *single* fiber pair already forces the gap
  to be at least `ε` (`spread_gap` at `n = 1`).

* **the naive converse fails** (`gap_zero_of_identical_members`,
  `gap_zero_not_epsInvisible`): a portfolio of indistinguishable members has dial
  gain `0` on *every* observation, and an explicit two-instance example with gain
  `0` fails to be `ε`-invisible for any `ε < 1` and any mean profile.  A null dial
  measurement is therefore one-sided evidence only.

Everything is finite and rational; no measure theory is involved.
-/

open Probability.PortfolioRegret

open Finset

variable {Ω O S : Type*}

/-! ## ε-invisibility -/





/-! ## The two ends of the sandwich -/



/-! ## Stability of the no-dial-edge theorem -/




/-! ## Sharpness of the constant `2`

The "anti-diagonal" portfolio on `Fin (n+1)`: instance `o` is its own fiber, the
`o`-th member is the unique winner there (cost `-1`) and every other member pays
`+1`.  All members have the same global mean, so the portfolio is `1`-invisible,
yet an optimal dial saves `2 n / (n + 1)`. -/








theorem fiberVal_spread (n : ℕ) (o s : Fin (n + 1)) :
    fiberVal (spreadW n) (spreadCost n) id o s = (1 / (n + 1)) * spreadCost n o s := by
  simp [fiberVal, Finset.filter_eq', spreadW]







/-! ## The naive converse fails

A zero dial gain does **not** certify `eps`-invisibility: if the members of the
portfolio are indistinguishable, no dial can gain anything however unbalanced the
fibers are. -/







open Probability.PortfolioRegret in
theorem solution(n : ℕ) :
    dialValue (spreadW n) (spreadCost n) id = -1 := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hfib : ∀ o : Fin (n + 1),
      univ.inf' univ_nonempty (fiberVal (spreadW n) (spreadCost n) id o)
        = -(1 / ((n : ℚ) + 1)) := by
    intro o
    refine le_antisymm ?_ ?_
    · have h := Finset.inf'_le (fiberVal (spreadW n) (spreadCost n) id o) (mem_univ o)
      rw [fiberVal_spread] at h
      simpa [spreadCost] using h
    · refine Finset.le_inf' univ_nonempty _ fun s _ => ?_
      rw [fiberVal_spread]
      by_cases h : o = s
      · simp [spreadCost, h]
      · simp only [spreadCost, if_neg h, mul_one]
        have : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
        linarith
  simp only [dialValue]
  rw [Finset.sum_congr rfl fun o _ => hfib o]
  simp [Finset.sum_const, Finset.card_univ]
  field_simp
