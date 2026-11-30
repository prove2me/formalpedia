-- Prove2me | Theorems.hex_f0.hex_92.Thm_Kyprianou_Ch05_strictPassageRestartExactV1
-- name    : Kyprianou.Ch05.strictPassageRestartExactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:33:32.392006+00:00
-- url     : https://prove2.me/theorems/f09233cb-864e-4fb6-ac76-d9c1e417a8f8
-- title:
--   strictPassageRestartExactV1
-- statement:
--   A strictly increasing path hits an upper level after a stopped position precisely when its shifted increment path hits the remaining positive gap; the two hit times add.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.strictPassageRestartExactV1
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (r : NNReal) (x : ℝ) (hx : 0 < x) (hr : f r < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    let g : NNReal → ℝ := fun u => f (r+u)-f r
    let z := x-f r
    (T (x,f) ≠ ⊤ ∧ f (T (x,f)).toNNReal = x) ↔
      (T (z,g) ≠ ⊤ ∧ g (T (z,g)).toNNReal = z ∧
        (T (x,f)).toNNReal = r+(T (z,g)).toNNReal) := by sorry
