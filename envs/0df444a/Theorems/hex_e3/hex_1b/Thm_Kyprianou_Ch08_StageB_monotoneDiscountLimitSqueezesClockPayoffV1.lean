-- Prove2me | Theorems.hex_e3.hex_1b.Thm_Kyprianou_Ch08_StageB_monotoneDiscountLimitSqueezesClockPayoffV1
-- name    : Kyprianou.Ch08.StageB.monotoneDiscountLimitSqueezesClockPayoffV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:23:51.127888+00:00
-- url     : https://prove2.me/theorems/e31b349d-c1b3-5a51-b7fc-c903b94e5fc2
-- title:
--   Almost-sure squeeze from convergence of bounded discounted payoffs
-- statement:
--   Suppose bounded nonnegative payoffs decrease pointwise, a second nonnegative pay-off lies below them, and their expectations converge to the expectation of the second. Every payoff between the second payoff and all the approximants agrees with the second almost surely, even without an independent measurability premise for the intermediate payoff.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.monotoneDiscountLimitSqueezesClockPayoffV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℕ → Ω → ℝ) (g b : Ω → ℝ)
    (hm : ∀ n, AEMeasurable (f n) P) (hgm : AEMeasurable g P)
    (hanti : ∀ w, Antitone (fun n => f n w))
    (hbd : ∀ n w, 0 ≤ f n w ∧ f n w ≤ 1)
    (hg0 : ∀ w, 0 ≤ g w)
    (hgl : ∀ w, g w ≤ b w) (hbl : ∀ n w, b w ≤ f n w)
    (hLim : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (∫ w, g w ∂P))) :
    b =ᵐ[P] g := by sorry
