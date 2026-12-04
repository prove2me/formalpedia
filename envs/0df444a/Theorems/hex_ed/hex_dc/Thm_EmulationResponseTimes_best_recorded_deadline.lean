-- Prove2me | Theorems.hex_ed.hex_dc.Thm_EmulationResponseTimes_best_recorded_deadline
-- name    : EmulationResponseTimes.best_recorded_deadline
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T00:23:27.872808+00:00
-- url     : https://prove2.me/theorems/eddc64ce-6468-5392-9fc8-57a156134623
-- title:
--   A single recorded deadline attains total variation for two binned exponential response times
-- statement:
--   Consider two models of the time until the same observable first response, with survival probability exp(-r t) for t ≥ 0. Take rates 0 ≤ slow ≤ fast and any finite sequence of recording times 0 = c₀ ≤ ⋯ ≤ cₙ. A record specifies the interval (cᵢ,cᵢ₊₁] of the first response or reports that no response was seen by cₙ. Show that there is a recorded deadline cₖ such that the fast-minus-slow probability difference of responding by cₖ equals exp(-slow cₖ) - exp(-fast cₖ) and bounds the absolute probability difference of every event definable from the record. Equal rates, rate zero, repeated recording times and n = 0 are allowed. The last category is part of the event space.
-- source:
--   Original finite-observation exercise. S. Karlin and H. Rubin, The Theory of Decision Procedures for Distributions with Monotone Likelihood Ratio (1956), https://doi.org/10.1214/aoms/1177728259 . T. Spork et al., Approximate Probabilistic Bisimulation for Continuous-Time Markov Chains (2025), https://doi.org/10.1007/978-3-031-98679-6_3 . B. W. Turnbull, The Empirical Distribution Function with Arbitrarily Grouped, Censored and Truncated Data (1976), https://doi.org/10.1111/j.2517-6161.1976.tb01597.x . Here the first event is observable, and the recorded time is grouped on a given finite grid with a final no-response category.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationResponseTimes
theorem best_recorded_deadline (n : Nat) (cut : Fin (n + 1) → ℝ)
    (hzero : cut 0 = 0) (horder : Monotone cut)
    (slow fast : ℝ) (hs : 0 ≤ slow) (hf : slow ≤ fast) :
    let mass (r : ℝ) (i : Fin (n + 1)) : ℝ :=
      Fin.lastCases (motive := fun _ => ℝ) (Real.exp (-r * cut (Fin.last n)))
        (fun j : Fin n => Real.exp (-r * cut j.castSucc) - Real.exp (-r * cut j.succ)) i
    let gap (t : ℝ) := Real.exp (-slow * t) - Real.exp (-fast * t)
    ∃ k : Fin (n + 1),
      (∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j < k),
          (mass fast i - mass slow i)) = gap (cut k) ∧
      ∀ event : Finset (Fin (n + 1)),
        |∑ i ∈ event, (mass fast i - mass slow i)| ≤ gap (cut k) := by sorry
end EmulationResponseTimes
