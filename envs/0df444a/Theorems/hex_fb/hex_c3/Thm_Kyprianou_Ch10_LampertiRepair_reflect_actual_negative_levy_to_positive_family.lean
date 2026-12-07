-- Prove2me | Theorems.hex_fb.hex_c3.Thm_Kyprianou_Ch10_LampertiRepair_reflect_actual_negative_levy_to_positive_family
-- name    : Kyprianou.Ch10.LampertiRepair.reflect_actual_negative_levy_to_positive_family
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:48:53.300003+00:00
-- url     : https://prove2.me/theorems/fbc3f27f-c47a-5ee6-9b6e-396185aa53b3
-- title:
--   Reflection and translation give genuine spectrally positive driver laws
-- statement:
--   Reflect the original spectrally negative path, then shift its starting coordinate. The verified raw exponent and nonmonotonicity comparison retain their exact signs.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reflect_actual_negative_levy_to_positive_family {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (D : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (T : Mechanism.Parameters)
    (hψ : ∀ q : Time, D.ψ (q : ℝ) = Mechanism.psi T q + (T.killing : ℝ)) :
    ∃ Z : Levy.PositiveJumpPaths (ℝ × Ω),
      (∀ x, Z.law x = (Measure.dirac x).prod P) ∧
      (∀ t p, Z.path t p = p.1 - D.X t p.2) ∧ Levy.HasLevyLaw Z ∧
      (∀ t q : Time,
        (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * Z.path t w))) ∂Z.law 0) =
          ENNReal.ofReal (Real.exp ((t : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) ∧
      ∀ x : ℝ, (¬ ∀ᵐ p ∂Z.law x, Monotone (fun t => Z.path t p)) →
        ¬ ∀ᵐ w ∂P, Antitone (fun t => D.X t w) := by
  sorry
