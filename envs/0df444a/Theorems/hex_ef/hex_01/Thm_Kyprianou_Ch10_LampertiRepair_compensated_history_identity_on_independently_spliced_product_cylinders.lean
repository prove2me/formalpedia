-- Prove2me | Theorems.hex_ef.hex_01.Thm_Kyprianou_Ch10_LampertiRepair_compensated_history_identity_on_independently_spliced_product_cylinders
-- name    : Kyprianou.Ch10.LampertiRepair.compensated_history_identity_on_independently_spliced_product_cylinders
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:27:45.738153+00:00
-- url     : https://prove2.me/theorems/ef017d61-0bf6-5c67-93ce-6041d7347bcd
-- title:
--   The independently spliced test has the compensated identity on whole earlier cylinders
-- statement:
--   Before continuation the earlier event is an original-history event and the mean compensation is unchanged; after continuation each fixed original-path section uses its own elapsed copy history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.compensated_history_identity_on_independently_spliced_product_cylinders {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (D A : Set Ω) (C : Set (Ω × ξ)) (hD : MeasurableSet D)
    (hA : MeasurableSet A) (hAD : A ⊆ D) (hC : MeasurableSet C)
    (hBeforeCylinder : C ∩ (D ×ˢ (univ : Set ξ)) = A ×ˢ (univ : Set ξ))
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (S R : Ω → ℝ)
    (hMmean : ∀ᵐ w ∂(P.restrict A), (∫ z, M (w,z) ∂Q) = S w)
    (hNmean : ∀ᵐ w ∂(P.restrict A), (∫ z, N (w,z) ∂Q) = R w)
    (hEarly : (∫ w in A, S w ∂P) = ∫ w in A, R w ∂P)
    (hLate : ∀ᵐ w ∂(P.restrict Dᶜ),
      (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) =
        ∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) :
    (∫ p in C, M p ∂(P.prod Q)) = ∫ p in C, N p ∂(P.prod Q) := by sorry
