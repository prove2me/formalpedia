-- Prove2me | Theorems.hex_f7.hex_7d.Thm_MindUploadingTheory_eligibility_discounted_integral_bound
-- name    : MindUploadingTheory.eligibility_discounted_integral_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:53:34.88712+00:00
-- url     : https://prove2.me/theorems/f77d229e-085e-5b4f-bdae-57d794bd82f5
-- title:
--   Bounded modulation has a uniformly bounded discounted integral
-- statement:
--   If τ>0, D≥0, T≥0, and d is continuous on [0,T] with |d(t)|≤D, then the absolute value of the integral of d(t)exp(−t/τ) from zero to T is at most Dτ.
-- source:
--   https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/03-physics-biology-neuroscience.md, §B15, displayed three-factor learning equations and B15-L1/B15-L2. Classical differentiability on the finite interval and continuity of the modulation input are made explicit so the ordinary-ODE and integral formulas are well-defined. https://pmc.ncbi.nlm.nih.gov/articles/PMC4225776/ is biological motivation only, not the source of this mathematical theorem.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory

namespace MindUploadingTheory
theorem eligibility_discounted_integral_bound
    (τ D T : ℝ) (hτ : 0 < τ) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (d : ℝ → ℝ) (hd : ContinuousOn d (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, |d t| ≤ D) :
    |∫ t in (0 : ℝ)..T, d t * Real.exp (-t / τ)| ≤ D * τ := by sorry
end MindUploadingTheory
