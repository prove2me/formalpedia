-- Prove2me | solution 1 for ReorderL7.signflip_uniform_band
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T04:51:57.904214+00:00
-- url     : https://prove2.me/submissions/fc905965-1112-4b2f-b229-64187c1e7f2a

-- Sol generated from Novelty/ReorderExtremalitySignFlip.lean
import Mathlib
import Definitions.hex_e7.hex_1c.Def_Novelty_ReorderExtremalitySignFlip
import Theorems.hex_6b.hex_34.Thm_ReorderL7_sq_sqrt2
import Theorems.hex_8a.hex_8b.Thm_ReorderL7_sqrt2_pos
import Theorems.hex_7a.hex_73.Thm_ReorderL7_sqrt_one_add_pos
import Theorems.hex_c2.hex_43.Thm_ReorderL7_window_cmp_iff_root
/-
# GAP-L7 falsified and replaced: the extremal enumeration order is a *population*
# property, not a policy-level theorem

This file formalises the first half of the round-76 L7 deliverable: the
**falsification of "√N-descending is the extremal REORDER order"** and its
replacement by the *mass-sorting* theorem plus an exact **sign-flip law** with a
closed-form crossover.

## The action space

A `REORDER`-class policy commits, ex ante, to an enumeration `a₀, a₁, …` of the
candidate index set; test-blindness means the order may not consult the answers
of the probes it schedules.  Formally the object is a permutation of the slots
(`Equiv.Perm (Fin n)`), and the cost charged for a draw whose hit sits at slot
`i` is the number of probes `k+1` with `a k = i`.

## Main results

* `probeCost_masssort_le` (**L7-b, exchange theorem**) — the *mass-sorted*
  enumeration is extremal: if `w ∘ a` is antitone then no re-ordering of `a`
  has smaller expected probe cost.  This is the only order-optimality statement
  the action space supports; it says nothing about `√N`-descending.
* `pop_signflip` — for an arbitrary finite population of balance ratios
  `r = q/p ∈ [1,2)` the window-ascending policy beats the window-descending one
  **iff** `E[1/√r] < (2+√2)/4`; equivalently, in the reciprocal convention of
  the ledger, iff the crossover constant `crossoverRecip = 4 - 2√2 ≈ 1.1716` is
  passed (`crossoverRecip_eq`, `crossoverRecip_bounds`).
* `meanInvSqrt_eq` — for the uniform band `r ~ U[1, 1+δ]` the population mean is
  exactly `E[1/√r] = 2/(1+√(1+δ))` (computed from `∫ r^(-1/2)`).
* `signflip_uniform_band` — the **sign-flip law with closed-form crossover**:
  window-ascending beats window-descending on the band `U[1,1+δ]`
  **iff `δ > 80 - 56√2 ≈ 0.80404`**.
* `hard_balance_tilt`, `hard_balance_ratio` — at hard balance (`q < 2p`, i.e.
  `δ = 1`) the population tilt is exactly `√2 - 1 ≈ 0.4142` (bottom-heavy) and
  descending costs exactly `√2` times ascending.
* `L7_as_drafted_false` — the falsification proper: two admissible balanced
  populations on which the *same* two policies swap winners.  Hence no
  policy-level theorem can name a universal extremal order.

-- !-- Lab Notes -- !--
-- Verifier pools (n = 2400 / 2400 / 1600 / 500): hard-balanced generators come
-- out bottom-heavy with measured tilt z = 0.4095–0.4148 against the analytic
-- value √2 - 1 = 0.41421 proved here (`hard_balance_tilt`); narrow bands come
-- out top-heavy (z ≈ 0.65, matching `meanInvSqrt (1/2)`), descending extremal.
-- The paper-137 pool sits between the two, which is why 137's descending win
-- (asc/desc = 1.078x) is *refined* and not contradicted by this file.
-/

open ReorderL7

open Finset

noncomputable section

/-! ## 1.  The REORDER action space and the exchange theorem -/





/-! ## 2.  The window model for hard-balanced semiprime generators

Write `N = p·q` with `p ≤ q` and balance ratio `r = q/p ∈ [1, 1+δ]`, so that
`p/√N = 1/√r`.  A generator that advertises `q < 2p` licenses the *balance
window* `[√N/√2, √N]`, which the policy commits to ex ante.  Measured in units
of `√N`, a window scan started at the bottom pays `1/√r - 1/√2` and a scan
started at the top pays `1 - 1/√r`. -/










/-! ### The population law: which order wins is a property of the population -/


/-! ## 3.  The uniform band `r ~ U[1, 1+δ]` : exact mean and closed-form crossover -/










lemma crossoverWidth_root_pos : (0:ℝ) < 7 - 4 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := sq_sqrt2
  have hpos := sqrt2_pos
  nlinarith [hs, hpos]



/-! ## 4.  The falsification -/





open ReorderL7 in
theorem solution{delta : ℝ} (h : 0 < delta) :
    (meanInvSqrt delta - 1 / Real.sqrt 2 < 1 - meanInvSqrt delta) ↔ crossoverWidth < delta := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := sq_sqrt2
  have hpos2 := sqrt2_pos
  have hc := crossoverWidth_root_pos
  have hs : Real.sqrt (1 + delta) * Real.sqrt (1 + delta) = 1 + delta :=
    Real.mul_self_sqrt (by linarith)
  have hspos : 0 < Real.sqrt (1 + delta) := by
    have := sqrt_one_add_pos h; linarith
  rw [window_cmp_iff_root h, crossoverWidth]
  constructor
  · intro hlt
    nlinarith [hs, hs2, hpos2, hspos, hc, hlt]
  · intro hlt
    nlinarith [hs, hs2, hpos2, hspos, hc, hlt]
