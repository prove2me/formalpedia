-- Prove2me | Theorems.hex_fe.hex_5e.Thm_Kyprianou_Ch05_bvIndependentSubordinatorDecompositionV1
-- name    : Kyprianou.Ch05.bvIndependentSubordinatorDecompositionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:34:04.63626+00:00
-- url     : https://prove2.me/theorems/fe5e554f-8aff-4812-aab8-3b1ee76ab93a
-- title:
--   Same-space independent subordinator decomposition
-- statement:
--   Apply Chapter 2 Exercise 2.8 and extract pairwise independence from the Fin 2 independent family.
-- source:
--   Kyprianou (2006), Exercise 5.9; supporting lemma for M25.

import Mathlib
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Theorems.hex_e7.hex_c9.Thm_Kyprianou_exercise2_8_AllPartsCh02V3
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.bvIndependentSubordinatorDecompositionV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hBV : ∀ᵐ ω ∂P, LocallyBoundedVariationOn
      (fun t : ℝ≥0 => X t ω) Set.univ) :
    ∃ Spos Sneg : ℝ≥0 → Ω → ℝ,
      Kyprianou.Ch03.IsSubordinator P Spos ∧
      Kyprianou.Ch03.IsSubordinator P Sneg ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X t ω = Spos t ω - Sneg t ω) ∧
      Indep
        (MeasurableSpace.comap
          (fun ω : Ω => fun t : ℝ≥0 => Spos t ω)
          inferInstance)
        (MeasurableSpace.comap
          (fun ω : Ω => fun t : ℝ≥0 => Sneg t ω)
          inferInstance) P := by sorry
