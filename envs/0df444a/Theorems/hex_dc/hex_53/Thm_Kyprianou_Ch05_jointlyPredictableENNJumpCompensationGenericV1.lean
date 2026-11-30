-- Prove2me | Theorems.hex_dc.hex_53.Thm_Kyprianou_Ch05_jointlyPredictableENNJumpCompensationGenericV1
-- name    : Kyprianou.Ch05.jointlyPredictableENNJumpCompensationGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:31.644804+00:00
-- url     : https://prove2.me/theorems/dc53c085-a935-4143-9681-4537e2e28acd
-- title:
--   Generic mark-space extension: jointlyPredictableENNJumpCompensation
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: jointlyPredictableENNJumpCompensation.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

theorem Kyprianou.Ch05.jointlyPredictableENNJumpCompensationGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hFuture : ∀ (u v : NNReal) (B : Set E),
      u ≤ v → MeasurableSet B →
      ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (fun w => N.N w (Set.Ioc (u : Real) (v : Real) ×ˢ B))
          inferInstance) (F u) P)
    (psi : Real → E → Omega → ENNReal)
    (hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Omega) × E => psi (z.1.1 : Real) z.2 z.1.2)) :
    ∀ t : NNReal,
      (∫⁻ omega, (∫⁻ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
        psi z.1 z.2 omega ∂(N.N omega)) ∂P) =
      (∫⁻ omega, (∫⁻ s in Set.Icc (0 : Real) (t : Real),
        (∫⁻ x, psi s x omega ∂levyMeasure) ∂volume) ∂P) := by sorry
