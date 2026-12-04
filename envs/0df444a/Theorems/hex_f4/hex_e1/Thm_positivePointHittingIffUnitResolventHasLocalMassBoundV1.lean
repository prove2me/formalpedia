-- Prove2me | Theorems.hex_f4.hex_e1.Thm_positivePointHittingIffUnitResolventHasLocalMassBoundV1
-- name    : positivePointHittingIffUnitResolventHasLocalMassBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:36:27.101138+00:00
-- url     : https://prove2.me/theorems/f4e1092f-e753-558d-a4df-94303a38f9fb
-- title:
--   positivePointHittingIffUnitResolventHasLocalMassBoundV1
-- statement:
--   Automatically extracted helper theorem positivePointHittingIffUnitResolventHasLocalMassBoundV1 from oversized parent candidate 0af47b713d5aa28acf37edcb68c588c338e676f789f0e4f87a56b4f27f4f3f41.
-- source:
--   candidate-decomposition:1d4f1d83-6419-58ca-9174-dbc056faab21:0af47b713d5aa28acf37edcb68c588c338e676f789f0e4f87a56b4f27f4f3f41

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem positivePointHittingIffUnitResolventHasLocalMassBoundV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1) :
    {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty ↔
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
      ENNReal.ofReal ((2:ℝ)^n) * M {x | |x| ≤ (((2:ℝ)^n)⁻¹)} ≤ C := by sorry
