-- Prove2me | Theorems.hex_de.hex_b9.Thm_actualLadderRenewalMassPositiveOnEveryNearZeroBandV1
-- name    : actualLadderRenewalMassPositiveOnEveryNearZeroBandV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:57:10.05477+00:00
-- url     : https://prove2.me/theorems/deb9ed30-0f77-5b29-a40f-287bc299bd31
-- title:
--   The actual ladder renewal measure charges every positive band from zero
-- statement:
--   Suppose the actual inverse-clock running height of a real Lévy process has its killed Laplace transform at unit height parameter exponential in the ladder index. Then each closed height interval [0,x] of positive length has strictly positive actual ladder renewal measure. This applies to the reflected process for descending ladder renewal.
-- source:
--   Kyprianou (2006), Exercise 7.4(i): lower bound on descending renewal mass in Vigon’s identity.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualLadderRenewalMassPositiveOnEveryNearZeroBandV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (W : Measure ℝ) (u : ℝ)
    (hX : IsRealLevyProcess P X)
    (hLaplace : ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0 : ℝ)
        else Real.exp (-runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*u))
    (hW : ∀ B : Set ℝ, MeasurableSet B → W B =
      ∫⁻ r : ℝ in Ici 0, P {w | let tau := inverseLocalTime L r.toNNReal w
        tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B} ∂volume) :
    ∀ x : ℝ, 0 < x → 0 < W (Icc 0 x) := by
  sorry
