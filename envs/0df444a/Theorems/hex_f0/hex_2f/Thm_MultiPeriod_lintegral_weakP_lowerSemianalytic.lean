-- Prove2me | Theorems.hex_f0.hex_2f.Thm_MultiPeriod_lintegral_weakP_lowerSemianalytic
-- name    : MultiPeriod.lintegral_weakP_lowerSemianalytic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:12:17.138326+00:00
-- url     : https://prove2.me/theorems/f02f6741-4747-4f1e-bbf9-cbe29a1a4937
-- title:
--   Multi Period: lintegral weak P lower Semianalytic
-- statement:
--   BS 7.48 for the evaluation kernel `(h, γ) ↦ γ`: integrating a lower
--       semianalytic function of the extended history against the second
--       coordinate is lower semianalytic on the product of the history space
--       with the space of probability measures.
--
--   Source: https://github.com/MaxWellApexLab/BicausalOT-palomar/blob/3fe500ff64a75d7ab71b474d0c656d5471f62992/BicausalOT/SemianalyticValue.lean#L119-L135
-- source:
--   https://github.com/MaxWellApexLab/BicausalOT-palomar/blob/3fe500ff64a75d7ab71b474d0c656d5471f62992/BicausalOT/SemianalyticValue.lean#L119-L135

import Definitions.hex_7b.hex_dc.Def_BicausalOT_MultiPeriodTopology
import Definitions.hex_85.hex_1e.Def_BicausalOT_FeasNonempty
import Definitions.hex_94.hex_1a.Def_BicausalOT_DescriptiveSetTheory_LsaAlgebra
import Definitions.hex_a6.hex_51.Def_BicausalOT_DescriptiveSetTheory_KernelIntegral
import Definitions.hex_8b.hex_ca.Def_BicausalOT_DescriptiveSetTheory_ProbabilityMeasurePolish
import Definitions.hex_a4.hex_13.Def_BicausalOT_SemianalyticValue
set_option autoImplicit false
open MeasureTheory Set ENNReal
noncomputable section
open MultiPeriod
variable {X Y : ℕ → Type*}
  [∀ n, TopologicalSpace (X n)] [∀ n, PolishSpace (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
  [∀ n, TopologicalSpace (Y n)] [∀ n, PolishSpace (Y n)]
  [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
variable (κμ : (t : ℕ) → XHist X t → Measure (X (t + 1)))
variable (κν : (t : ℕ) → YHist Y t → Measure (Y (t + 1)))
variable (c : (t : ℕ) → PairHist X Y t → ℝ≥0∞)

theorem MultiPeriod.lintegral_weakP_lowerSemianalytic (t : ℕ)
    {f : PairHist X Y (t + 1) → ℝ≥0∞} (hf : IsLowerSemianalytic f) :
    IsLowerSemianalytic
      (fun p : PairHist X Y t × WeakP (X (t + 1) × Y (t + 1)) =>
        ∫⁻ z, f (p.1, z) ∂p.2.toMeasure) := by sorry
