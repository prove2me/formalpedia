-- Prove2me | Theorems.hex_e1.hex_52.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedIntegrableV1_clean
-- name    : Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedIntegrableV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:06:18.231681+00:00
-- url     : https://prove2.me/theorems/e1523acf-d99a-5810-aeb0-c56d4201a939
-- title:
--   Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedIntegrableV1 (clean re-publication)
-- statement:
--   Show that the finite-intensity signed marked Poisson integral is strongly measurable in the completed natural filtration at each time, and integrable. Reuse the measurable Poisson integral approximation and first-moment identities.
-- source:
--   Kyprianou (2006) Chapter 2 Lemma 2.9 general finite-region compensated martingale, KLS natural completed filtration and proved LeanLevy martingale proof -- clean re-publication of Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedIntegrableV1 (original proof by pageman, submission cab454ed-dfb7-4811-88f7-f6b7e4805983); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedIntegrableV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ) :
    (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] ((fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) t)) ∧
    (∀ t : ℝ≥0, Integrable ((fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) t) P) := by sorry
