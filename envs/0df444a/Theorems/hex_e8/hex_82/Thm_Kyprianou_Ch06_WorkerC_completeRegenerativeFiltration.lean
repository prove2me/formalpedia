-- Prove2me | Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
-- name    : Kyprianou.Ch06.WorkerC.completeRegenerativeFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:11:58.446897+00:00
-- url     : https://prove2.me/theorems/e8826083-0ff0-47f0-9908-1f239ff14228
-- title:
--   Completion and almost sure transfer of regenerative filtrations
-- statement:
--   On a complete measure space, extend a bounded monotone filtration by almost sure equality of sets. Adaptation, survival measurability and the regenerative measure identity then transfer to almost surely equal versions.
-- source:
--   Kyprianou Chapter 6, Theorem 6.10 auxiliary measure theory

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Completing a regenerative filtration by ambient null events permits
adaptedness and regeneration to transfer to simultaneous a.e. versions. -/

theorem Kyprianou.Ch06.WorkerC.completeRegenerativeFiltration {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [P.IsComplete]
    (G : NNReal → MeasurableSpace Omega) (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (Z Y : NNReal → Omega → NNReal × NNReal)
    (R S : NNReal → Set Omega)
    (hZ : ∀ t, @Measurable Omega (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, MeasurableSet[G t] (R t))
    (hZY : ∀ t, Z t =ᵐ[P] Y t) (hRS : ∀ t, R t =ᵐ[P] S t)
    (hReg : ∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
        P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) :
    ∃ H : NNReal → MeasurableSpace Omega,
      Monotone H ∧ (∀ t, H t ≤ m) ∧
      (∀ t, @Measurable Omega (NNReal × NNReal) (H t) inferInstance (Y t)) ∧
      (∀ t, MeasurableSet[H t] (S t)) ∧
      (∀ s t, ∀ D : Set Omega, MeasurableSet[H s] D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B)) := by
  sorry
