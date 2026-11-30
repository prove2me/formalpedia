-- Prove2me | solution 1 for ErdosProblems.Erdos243.PaperCompleteR20.normalisedCubicError_of_literal_ratio_error
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-25T01:09:59.703917+00:00
-- url     : https://prove2.me/submissions/085ae761-c100-4b40-af15-aca538c601b2

import Definitions.hex_8d.hex_fb.Def_ErdosProblems_Erdos243_PaperCompleteR20_CubicRateFiniteDifference
import Definitions.hex_cb.hex_9e.Def_ErdosProblems_Erdos243_PaperCompleteR20_CubicRateDifferenceLimits
import Definitions.hex_b6.hex_b5.Def_ErdosProblems_Erdos243_PaperCompleteR20_CubicRateResidualStep
import Definitions.hex_dd.hex_ce.Def_ErdosProblems_Erdos243_PaperCompleteR20_CubicRateDefect
import Definitions.hex_89.hex_3e.Def_ErdosProblems_Erdos243_PaperCompleteR20_CubicRateNormalisation
import Definitions.hex_71.hex_e5.Def_ErdosProblems_Erdos243_PaperCompleteR20_CubicRateQuotientIncrement
import Definitions.hex_17.hex_8f.Def_ErdosProblems_Erdos243_PaperCompleteR20_CubicRateQuotientBounded
import Theorems.hex_69.hex_f1.Thm_ErdosProblems_Erdos243_PaperCompleteR20_cubicQuotient_eventually_bounded_of_ratio_error
import Theorems.hex_66.hex_9c.Thm_ErdosProblems_Erdos243_PaperCompleteR20_cubicQuotient_increment_scaled_tendsto_zero
import Theorems.hex_1e.hex_d1.Thm_ErdosProblems_Erdos243_PaperCompleteR20_normalisedCubicError_tendsto_zero_of_quotient_increment
import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Erdős 243: the literal cubic product asymptotic

This module closes the analytic producer.  It starts with the paper's literal
scaled ratio error, proves the quotient bounded through the convergent product,
then sums the resulting quotient increments to the `o(n⁻²)` tail estimate.
-/

noncomputable section

namespace ErdosProblems.Erdos243.PaperCompleteR20
open Filter
end ErdosProblems.Erdos243.PaperCompleteR20

open Filter
open ErdosProblems in
open ErdosProblems.Erdos243 in
open ErdosProblems.Erdos243.PaperCompleteR20 in
theorem solution
    (C : ℕ → ℝ)
    (hC : ∀ᶠ n in atTop, C n ≠ 0)
    (hratio : Tendsto
      (fun n : ℕ => (n : ℝ) ^ 3 * cubicRatioError C n) atTop (nhds 0)) :
    ∃ K : ℝ, Tendsto (normalisedCubicError C K) atTop (nhds 0) := by
  have hbounded := cubicQuotient_eventually_bounded_of_ratio_error C hC hratio
  have hincr := cubicQuotient_increment_scaled_tendsto_zero C hC hbounded hratio
  exact normalisedCubicError_tendsto_zero_of_quotient_increment C hincr
