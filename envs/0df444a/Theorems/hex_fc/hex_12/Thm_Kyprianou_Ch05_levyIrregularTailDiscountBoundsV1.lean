-- Prove2me | Theorems.hex_fc.hex_12.Thm_Kyprianou_Ch05_levyIrregularTailDiscountBoundsV1
-- name    : Kyprianou.Ch05.levyIrregularTailDiscountBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:36:01.708615+00:00
-- url     : https://prove2.me/theorems/fc12391c-1db6-5f66-bfa8-97eddab0c082
-- title:
--   Discounted irregular-tail clocks obey the strong Markov bounds
-- statement:
--   The tail clock is no later than the singleton clock. On a finite limiting clock it is a strictly later return to zero. Its discount is bounded by the strictly future zero-hit payoff from each finite tail stop. Factorise by strong Markov, then bound the opposite-level payoff by its tail supremum.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyIrregularTailDiscountBoundsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0) (hy0 : Tendsto y atTop (nhds 0))
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0) :
    let Tn := fun n w => ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y (n+j)} w
    let T := fun w => ⨆ n : ℕ, Tn n w
    let D := fun t : WithTop ℝ≥0 => if t = ⊤ then 0 else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : ℝ≥0) : ℝ)))
    let L := ∫⁻ w, D (T w) ∂P
    (∀ n, H (y n) ≤ ∫⁻ w, D (Tn n w) ∂P) ∧
    (∀ n, L ≤ (∫⁻ w, D (Tn n w) ∂P) * (⨆ j : ℕ, H (-y (n+j)))) := by sorry
