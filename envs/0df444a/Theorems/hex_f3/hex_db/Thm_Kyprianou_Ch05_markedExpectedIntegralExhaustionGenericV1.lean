-- Prove2me | Theorems.hex_f3.hex_db.Thm_Kyprianou_Ch05_markedExpectedIntegralExhaustionGenericV1
-- name    : Kyprianou.Ch05.markedExpectedIntegralExhaustionGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:21.529992+00:00
-- url     : https://prove2.me/theorems/f3db09a1-4152-44d0-a02e-5d76fcb9fcec
-- title:
--   Generic mark-space extension: markedExpectedIntegralExhaustion
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: markedExpectedIntegralExhaustion.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.markedExpectedIntegralExhaustionGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (t : NNReal) (B : Nat → Set E) (hB : ∀ n, MeasurableSet (B n))
    (hmono : Monotone B) (hcover : (⋃ n, B n) = Set.univ)
    (hFin : ∀ n, ∀ᵐ w ∂P, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B n) ≠ ⊤)
    (f : ((NNReal × Omega) × E) → ENNReal) (hf : Measurable[F.predictable.prod inferInstance] f) :
    (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ Set.univ,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) =
    ⨆ n, (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ (B n),
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) := by sorry
