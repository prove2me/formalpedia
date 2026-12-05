-- Prove2me | Theorems.hex_de.hex_bd.Thm_Kyprianou_Ch08_StageB_originalCompetingComponentsAvramJointFiltrationV1
-- name    : Kyprianou.Ch08.StageB.originalCompetingComponentsAvramJointFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:48:04.824595+00:00
-- url     : https://prove2.me/theorems/debd6094-2a3c-5724-8002-dc86fdffd80e
-- title:
--   Original Competing Components Avram Joint Filtration
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d5.hex_a7.Thm_Kyprianou_Ch08_StageB_avramIndependentComponentsJointFiltrationV1
import Theorems.hex_51.hex_b9.Thm_Kyprianou_Ch08_StageB_originalSpectrallyNegativeComponentAvramRepresentativeV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.originalCompetingComponentsAvramJointFiltrationV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (T : Fin n → LevyKhintchineTriple)
    (hC : HasIndependentCompetingLevyComponents P n C D T)
    (hI : iIndepFun (fun i w t => C.component i t w) P) :
    ∃ F : Filtration ℝ≥0 mΩ,
      ∃ B : Fin n → AvramDividend.Classical.SpectrallyNegativeLevy P F,
        (∀ᵐ w ∂P, ∀ i t, (B i).X t w = C.component i t w) ∧
        ∀ i, (B i).ν = (T i).levyMeasure ∧ (B i).c = (T i).drift ∧
          (B i).σ^2 = ((T i).gaussianVariance : ℝ) := by sorry
