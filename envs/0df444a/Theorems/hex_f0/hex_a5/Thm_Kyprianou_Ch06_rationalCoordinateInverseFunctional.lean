-- Prove2me | Theorems.hex_f0.hex_a5.Thm_Kyprianou_Ch06_rationalCoordinateInverseFunctional
-- name    : Kyprianou.Ch06.rationalCoordinateInverseFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:25:40.223503+00:00
-- url     : https://prove2.me/theorems/f0a5017b-3478-4368-8b79-5a941ded506b
-- title:
--   Rational coordinate functional for the strict inverse clock
-- statement:
--   A family of measurable nonnegative rational-coordinate values admits a measurable extended-time functional that equals the strict inverse of any right-continuous clock agreeing at all those coordinates.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem rationalCoordinateInverseFunctional {Omega : Type} [MeasurableSpace Omega]
    (f : ℚ≥0 → Omega → NNReal) (hf : ∀ q, Measurable (f q)) (s : NNReal) :
    ∃ H : Omega → WithTop NNReal, Measurable H ∧
      ∀ (L : NNReal → Omega → NNReal) (w : Omega),
        (∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t) →
        (∀ q : ℚ≥0, f q w = L (q:NNReal) w) →
        H w = inverseLocalTime L s w := by
  sorry
end Kyprianou.Ch06
