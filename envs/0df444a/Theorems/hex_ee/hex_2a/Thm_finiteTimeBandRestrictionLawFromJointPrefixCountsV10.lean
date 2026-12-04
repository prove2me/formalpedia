-- Prove2me | Theorems.hex_ee.hex_2a.Thm_finiteTimeBandRestrictionLawFromJointPrefixCountsV10
-- name    : finiteTimeBandRestrictionLawFromJointPrefixCountsV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:03.769776+00:00
-- url     : https://prove2.me/theorems/ee2afaa2-515a-565e-a1f1-8c25d0ff870c
-- title:
--   Marked random measure law on a finite time and mark window
-- statement:
--   Joint prefix count laws on rectangles determine the random measure restricted to a bounded time interval and a measurable mark band, provided its total count there is almost surely finite. Prefix times and measurable mark tests may be chosen jointly.
-- source:
--   Kyprianou Chapter 6 Theorem 6.15

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.Projective
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
open scoped ENNReal NNReal

theorem finiteTimeBandRestrictionLawFromJointPrefixCountsV10
    {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → Measure (NNReal × E)) (Y : Ω' → Measure (NNReal × E))
    (hX : Measurable X) (hY : Measurable Y)
    (H : NNReal) (D : Set E) (hD : MeasurableSet D)
    (hPX : ∀ᵐ w ∂P, X w (Ioc 0 H ×ˢ D) ≠ ⊤) (hQY : ∀ᵐ w ∂Q, Y w (Ioc 0 H ×ˢ D) ≠ ⊤)
    (hLaw : ∀ (J : Type) [Finite J] (t : J → NNReal), (∀ j, t j ≤ H) →
      ∀ B : J → Set E, (∀ j, MeasurableSet (B j)) → (∀ j, B j ⊆ D) →
      Measure.map (fun w j => X w (Ioc 0 (t j) ×ˢ B j)) P =
        Measure.map (fun w j => Y w (Ioc 0 (t j) ×ˢ B j)) Q) :
    Measure.map (fun w => (X w).restrict (Ioc 0 H ×ˢ D)) P =
      Measure.map (fun w => (Y w).restrict (Ioc 0 H ×ˢ D)) Q := by sorry
