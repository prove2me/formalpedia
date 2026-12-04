-- Prove2me | Theorems.hex_df.hex_63.Thm_normalizeLethalAtomicRepresentationOffMeasurableNullSetV9
-- name    : normalizeLethalAtomicRepresentationOffMeasurableNullSetV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:54:59.886631+00:00
-- url     : https://prove2.me/theorems/df63698f-93ae-5fc9-af4d-c7021569f66b
-- title:
--   Choose finite-rate point representations away from one measurable null set
-- statement:
--   An almost-everywhere atomic representation can be chosen on every sample by setting the measure and point set to zero on a measurable null set. The resulting measurable measure keeps the same law, and the representing points retain positive and distinct labels and finite bounded windows.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Count
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem normalizeLethalAtomicRepresentationOffMeasurableNullSetV9
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E] (R : Measure W)
    (N : W → Measure (NNReal × E)) (hN : Measurable N) (I : Set E)
    (hAtoms : ∀ᵐ w ∂ R, ∃ A : Set (NNReal × E),
      (∀ a ∈ A, 0 < a.1 ∧ a.2 ∈ I) ∧ (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      (∀ t : NNReal, {a ∈ A | a.1 ≤ t}.Finite) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    ∃ (M : W → Measure (NNReal × E)) (S : W → Set (NNReal × E)),
      Measurable M ∧ M =ᵐ[R] N ∧ ∀ w,
      (∀ a ∈ S w, 0 < a.1 ∧ a.2 ∈ I) ∧ (∀ a ∈ S w, ∀ b ∈ S w, a.1 = b.1 → a = b) ∧
      (∀ t : NNReal, {a ∈ S w | a.1 ≤ t}.Finite) ∧ M w = Measure.sum (fun a : S w => Measure.dirac a.val) := by sorry
