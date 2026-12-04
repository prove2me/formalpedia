-- Prove2me | Theorems.hex_f9.hex_55.Thm_positiveOriginLocusPrincipleExtendsToAnyNonpolarPointV1
-- name    : positiveOriginLocusPrincipleExtendsToAnyNonpolarPointV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:45:57.373156+00:00
-- url     : https://prove2.me/theorems/f9559b82-8afe-57ce-a321-b9dd2f3fd146
-- title:
--   Poisson perturbation extends the positive-volume principle to any nonpolar point
-- statement:
--   If positive-volume point hitting is known for origin returns along a suitable sequence of deterministic times with no atom at the origin, then it holds for every noncompound real Lévy process hitting at least one point with positive probability. The reduction uses an independent Poisson count perturbation and countably many Lebesgue-null translates.
-- source:
--   Bretagnolle (1971), Theorems 1–3; supporting lemma for Kyprianou Chapter 7, Theorem 7.12.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_db.hex_43.Thm_Kyprianou_Ch03_levyCommonMeasurableVersionV1
import Theorems.hex_de.hex_46.Thm_Kyprianou_Ch01_independentLevyProductSum
import Theorems.hex_7c.hex_17.Thm_Kyprianou_Ch01_isLevyProcess_realScale
import Theorems.hex_9d.hex_2f.Thm_Kyprianou_Ch05_positiveCountSectionTransfersPolarityV1
import Theorems.hex_8a.hex_db.Thm_Kyprianou_Ch05_rateOneRealPoissonCountExistsV1
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem positiveOriginLocusPrincipleExtendsToAnyNonpolarPointV1
    (hOrigin : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : NNReal → Ω → ℝ), IsRealLevyProcess P Z →
      ∀ s : ℕ → NNReal, (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
      (∀ n, ∀ᵐ w ∂P, Z (s n) w ≠ 0) →
      0 < P {w | ∃ t : NNReal, 0 < t ∧ Z t w = 0} →
      0 < volume {y | 0 < P {w | ∃ t : NNReal, 0 < t ∧ Z t w = y}})
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (hNon : ¬ IsCompoundPoissonProcess P X) :
    {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty →
      0 < volume {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := by sorry
