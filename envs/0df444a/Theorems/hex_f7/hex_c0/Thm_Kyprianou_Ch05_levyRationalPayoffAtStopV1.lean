-- Prove2me | Theorems.hex_f7.hex_c0.Thm_Kyprianou_Ch05_levyRationalPayoffAtStopV1
-- name    : Kyprianou.Ch05.levyRationalPayoffAtStopV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:28:03.982223+00:00
-- url     : https://prove2.me/theorems/f7c037bb-c8aa-4aa4-89a9-7fd57ab4892c
-- title:
--   Canonical rational hitting payoff after an extended stopping time
-- statement:
--   On the finite event of an extended stopping time, the canonical rational hitting payoff of future increments at the shifted target equals the genuine discounted future hitting payoff.
-- source:
--   Kyprianou (2006), Chapter 3; Bretagnolle (1971), Theorem 3

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyRationalPayoffAtStopV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (x : ℝ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ →
      let s := (τ w).untopD 0
      let A : ℝ≥0∞ := ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
        if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
          |(X (s + Real.toNNReal q) w - X s w) - (x - X s w)| <
            1 / ((n : ℝ) + 1)
        then (Real.toNNReal q : ℝ≥0∞) else ⊤
      (if A = ⊤ then 0 else ENNReal.ofReal (Real.exp (-A.toReal))) =
        ⨆ u : Ioi (0 : ℝ≥0),
          if X (s + (u : ℝ≥0)) w = x
          then ENNReal.ofReal (Real.exp (-((u : ℝ≥0) : ℝ))) else 0 := by sorry
