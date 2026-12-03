-- Prove2me | solution 1 for coeFn_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:25.765735+00:00
-- url     : https://prove2.me/submissions/12159961-eff1-4b39-bce1-148869f212ae

import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

open Filter MeasureTheory

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ENNReal} {ι : Type*} (s : Finset ι) (F : ι → Lp E p μ) :
    ((s.sum F : Lp E p μ) : Ω → E) =ᵐ[μ]
      fun ω => s.sum (fun i => (F i : Ω → E) ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (Lp.coeFn_zero E p μ)
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (F i) (s.sum F), ih] with ω hadd hsum
      simpa only [Pi.add_apply, hsum] using hadd
