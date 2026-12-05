-- Prove2me | Theorems.hex_df.hex_81.Thm_Kyprianou_Ch08_StageB_finiteImpulseCDFRecurrenceWithSign
-- name    : Kyprianou.Ch08.StageB.finiteImpulseCDFRecurrenceWithSign
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:04:44.241901+00:00
-- url     : https://prove2.me/theorems/df819430-bb11-5dff-ab60-b4ed1dc62ac5
-- title:
--   Finite ENNReal occupied renewal and the real CDF sign
-- statement:
--   The normalized scale-primitive quotient for finite occupation recurrence is nonnegative as a real value and its ENNReal image is the occupation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Data.ENNReal.Operations
import Theorems.hex_f2.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseOccupiedCDFAlgebra
import Mathlib.Data.ENNReal.Real

set_option autoImplicit false
open Kyprianou.Ch08.StageB
open scoped ENNReal

/-- Finite nonnegative renewal equations for the two grid occupations can be
moved to real algebra without losing a possible infinity at the type cast. -/

theorem Kyprianou.Ch08.StageB.finiteImpulseCDFRecurrenceWithSign (W J : ℝ → ℝ) (x a y d : ℝ) (F₀ F₁ : ℝ≥0∞)
    (hF₀ : F₀ ≠ ⊤) (hF₁ : F₁ ≠ ⊤)
    (hb : 0 < W (a+d)) (hd : W a < W (a+d)) (hr : 0 ≤ W (a-x)) (ha : 0 ≤ W a)
    (hN₀ : 0 ≤ W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0))
    (hN₁ : 0 ≤ W a * J (y+d) / W (a+d) - J y)
    (h₀ : F₀ = ENNReal.ofReal (W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0)) +
      ENNReal.ofReal (W (a-x) / W (a+d)) * F₁)
    (h₁ : F₁ = ENNReal.ofReal (W a * J (y+d) / W (a+d) - J y) +
      ENNReal.ofReal (W a / W (a+d)) * F₁) :
    let G := W (a-x) * ((J (y+d) - J y) / (W (a+d) - W a)) - J (max (y-x) 0)
    0 ≤ G ∧ F₀ = ENNReal.ofReal G := by sorry
