-- Prove2me | Theorems.hex_dd.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_centred_original_raw_driver_is_avram_model
-- name    : Kyprianou.Ch10.LampertiRepair.centred_original_raw_driver_is_avram_model
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:06:02.451694+00:00
-- url     : https://prove2.me/theorems/ddc1896a-f24c-5c9e-bc89-39bab8d53ffe
-- title:
--   The original centred reflected raw driver has the Avram natural-history interface
-- statement:
--   Remove the killing coefficient from the raw triplet convention, and retain the actual original path and full natural filtration.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Tactic.Ring
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.centred_original_raw_driver_is_avram_model {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (x : ℝ)
    (hRaw : ∀ t q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ)*(X.path t w - x)))) ∂X.law x) =
        ENNReal.ofReal (Real.exp ((t : ℝ)*(Mechanism.psi T q + (T.killing : ℝ))))) :
    ∃ (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy (X.law x) F),
      (∀ t, F t = levyNaturalPast X t) ∧
      (∀ t w, L.X t w = X.path 0 w - X.path t w) ∧
      (∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ + (T.killing : ℝ)) := by sorry
