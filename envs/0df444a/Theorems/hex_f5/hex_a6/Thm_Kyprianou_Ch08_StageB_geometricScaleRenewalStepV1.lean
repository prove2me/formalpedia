-- Prove2me | Theorems.hex_f5.hex_a6.Thm_Kyprianou_Ch08_StageB_geometricScaleRenewalStepV1
-- name    : Kyprianou.Ch08.StageB.geometricScaleRenewalStepV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:56:22.18105+00:00
-- url     : https://prove2.me/theorems/f5a644b1-e601-58a9-9da1-625e49aff16f
-- title:
--   One-step renewal equation for a geometric convolution measure
-- statement:
--   The finite scaled sum of all convolution powers can be split into its initial atom and one convolution of the kernel with the full sum. If the kernel is supported on positive levels, the positive part satisfies the corresponding renewal recursion.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.geometricScaleRenewalStepV1 (ν G : Measure ℝ) [SFinite ν] [SFinite G]
    (M : ℕ → Measure ℝ) [∀ n, SFinite (M n)]
    (h0 : M 0 = Measure.dirac (0 : ℝ))
    (hrec : ∀ n, M (n+1) = ν.conv (M n))
    (hG : G = Measure.sum M)
    (hν : ν (Iic (0 : ℝ)) = 0) (hGs : G (Iio (0 : ℝ)) = 0) (c : ℝ≥0∞) :
    (c • G).restrict (Ioi (0 : ℝ)) = ν.conv (c • G) ∧
    c • G = c • Measure.dirac (0 : ℝ) + (c • G).restrict (Ioi (0 : ℝ)) := by sorry
