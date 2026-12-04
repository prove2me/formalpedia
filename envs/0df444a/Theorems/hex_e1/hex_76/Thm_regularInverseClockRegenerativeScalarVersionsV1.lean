-- Prove2me | Theorems.hex_e1.hex_76.Thm_regularInverseClockRegenerativeScalarVersionsV1
-- name    : regularInverseClockRegenerativeScalarVersionsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:33:44.088418+00:00
-- url     : https://prove2.me/theorems/e176a812-d3cb-5bfe-8db8-c26a718cf68a
-- title:
--   Regenerative measurable scalar versions for a regular maximum clock
-- statement:
--   A continuous admissible maximum clock admits measurable versions of its scalar inverse times and survival sets in the natural scalar-clock filtration. On surviving levels the increment has the original defective law and is independent of that scalar past, without any compatibility assumption for the supplied position filtration.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem regularInverseClockRegenerativeScalarVersionsV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∃ (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
      (R : NNReal → Set Ω),
      Monotone G ∧ (∀ t, G t ≤ m) ∧
      (∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t)) ∧
      (∀ t, @MeasurableSet Ω (G t) (R t)) ∧
      Antitone R ∧
      (∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
        (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤)) ∧
      (∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D → ∀ B : Set (NNReal × NNReal),
        MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by sorry
