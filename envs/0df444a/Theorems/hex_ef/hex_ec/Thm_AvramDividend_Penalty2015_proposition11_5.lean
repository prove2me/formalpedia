-- Prove2me | Theorems.hex_ef.hex_ec.Thm_AvramDividend_Penalty2015_proposition11_5
-- name    : AvramDividend.Penalty2015.proposition11_5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:25:58.722811+00:00
-- url     : https://prove2.me/theorems/efec0d1e-f7bc-5ccc-ad86-3916e992f26d
-- title:
--   Proposition 11.5 (Consistency and optimality of the recursion)
-- statement:
--   At each stage the profile equals the value of the prefix multi-band policy and agrees with the optimum up to the current upper boundary. The full policy realises the limiting profile and the optimal value.
--
--   The multi-band feedback rule includes the finite accumulation boundaries of completed runs.
--
--   The corrected recursive theorem is conditional on HasRecursiveSeparation, the analytically stated original mixed-reward separation at every unfinished prefix and finite limit. This premise is explicitly outstanding for general positive fees; it is not a claim of optimality. The well-founded real index covers successive finite accumulation points without a finite-depth restart restriction.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 11.5.

import Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem proposition11_5 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hsep : HasRecursiveSeparation L q K W w)
    (R : BandRecursion) (hR : IsRecursiveBands L q K W w R) :
    (∀ i ∈ R.active, ∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ,
      IsMultiBandPolicy L q K x (prefixBands R i) D ∧
      policyValue L .through q K x w D = (R.stage i).profile x) ∧
    (∀ i ∈ R.active, ∀ x ∈ Icc 0 (R.stage i).upper,
      (R.stage i).profile x = optimalValue L .through q K w x) ∧
    ∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ, IsMultiBandPolicy L q K x R D ∧
      policyValue L .through q K x w D = recursiveProfile R x ∧
      recursiveProfile R x = optimalValue L .through q K w x := by
  sorry

end AvramDividend.Penalty2015
