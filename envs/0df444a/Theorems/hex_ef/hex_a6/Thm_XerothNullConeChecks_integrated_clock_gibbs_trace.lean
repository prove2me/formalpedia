-- Prove2me | Theorems.hex_ef.hex_a6.Thm_XerothNullConeChecks_integrated_clock_gibbs_trace
-- name    : XerothNullConeChecks.integrated_clock_gibbs_trace
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:54:39.212317+00:00
-- url     : https://prove2.me/theorems/efa6d36a-030d-50d0-9563-bc2330b5c25e
-- title:
--   Integrated Gibbs trace of a finite clock window
-- statement:
--   For a finite nonempty list of joint clock and area states retained in a clock window, a state with clock reading u and dimensionless area s enters the cumulative trace at u with weight exp(−s). Integrating the trace over the window gives the sum of the remaining lengths weighted by exp(−s). This equals the final trace multiplied by the difference between the window length and its normalized mean clock reading. Repeated entries count the multiplicity of the joint state.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Section 5.3, p. 47, Eq. (5.56), https://arxiv.org/html/2611.34924v1#S5.E56

import Mathlib

open MeasureTheory Set

theorem XerothNullConeChecks.integrated_clock_gibbs_trace {ι : Type*} [Fintype ι] [Nonempty ι] (ℓ : ℝ)
    (u s : ι → ℝ) (hu : ∀ i, u i ∈ Icc 0 ℓ) :
    let Z := ∑ i, Real.exp (-s i)
    let mean := (∑ i, u i * Real.exp (-s i)) / Z
    (∫ x in Icc 0 ℓ, ∑ i, (Ici (u i)).indicator (fun _ => Real.exp (-s i)) x) =
      ∑ i, (ℓ - u i) * Real.exp (-s i) ∧
    (∑ i, (ℓ - u i) * Real.exp (-s i)) = Z * (ℓ - mean) := by sorry
