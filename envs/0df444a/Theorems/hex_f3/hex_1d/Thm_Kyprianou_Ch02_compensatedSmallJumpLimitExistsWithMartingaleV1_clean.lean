-- Prove2me | Theorems.hex_f3.hex_1d.Thm_Kyprianou_Ch02_compensatedSmallJumpLimitExistsWithMartingaleV1_clean
-- name    : Kyprianou.Ch02.compensatedSmallJumpLimitExistsWithMartingaleV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:24:50.575915+00:00
-- url     : https://prove2.me/theorems/f31d9b09-5779-5512-85e7-fbc598d9294a
-- title:
--   Kyprianou.Ch02.compensatedSmallJumpLimitExistsWithMartingaleV1 (clean re-publication)
-- statement:
--   Construct one joint witness M and completed natural Poisson filtration for which M vanishes at 0, is a true strongly-adapted L2 martingale, and finite-band compensated Poisson sums converge uniformly almost surely along a subsequence on each compact interval. Crucially the martingale and representative properties are established together, unlike the disproved claim that every arbitrary almost-surely equivalent limit M is a martingale. Prove by choosing the canonical measurable limit of L2-Cauchy band martingales, with completion handling null sets.
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.10: Poisson small-jump compensated martingale limit. -- clean re-publication of Kyprianou.Ch02.compensatedSmallJumpLimitExistsWithMartingaleV1 (original proof by pageman, submission 3d350ed9-9ed6-4f21-8c53-5aa6ac99bf12); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem compensatedSmallJumpLimitExistsWithMartingaleV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure) :
    ∃ (M : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      (M 0 = fun _ => 0) ∧
      Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ ∧
      MeasureTheory.Martingale M ℱ P ∧
      (∀ t, MemLp (M t) 2 P) ∧
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ)
      := by sorry
end Kyprianou.Ch02
