-- Prove2me | Theorems.hex_e4.hex_11.Thm_Kyprianou_Ch06_WorkerA_bertMovingThresholdOccupationFinite
-- name    : Kyprianou.Ch06.WorkerA.bertMovingThresholdOccupationFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:41:14.283283+00:00
-- url     : https://prove2.me/theorems/e411a547-083f-4028-96d1-0e585dab5446
-- title:
--   Small positive occupation bounds the moving threshold integral
-- statement:
--   If the positive marginal probabilities are at most a quarter near zero and dominate half the Poisson large-jump probability at each eligible threshold, then finite positive occupation implies finite integral of the capped moving threshold.
-- source:
--   Maller (2018), specialised necessity time integration.

import Theorems.hex_2a.hex_5f.Thm_Kyprianou_Ch06_WorkerA_bertMovingTailThresholdIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertMovingThresholdOccupationFinite (mu : Measure Real) [SFinite mu]
    (r p : Real → Real) (hr : Measurable r)
    (T : Real) (hT : 0 < T) (hT1 : T < 1)
    (htail : ∀ x ∈ Ioo (0 : Real) 1, mu (Ici x) < ⊤)
    (hp : ∀ t ∈ Ioc (0 : Real) T, 0 ≤ p t ∧ p t ≤ 1/4)
    (hbound : ∀ t ∈ Ioc (0 : Real) T, ∀ x ∈ Ioo (0 : Real) 1, t ≤ r x →
      (1-Real.exp (-t*mu.real (Ici x)))/2 ≤ p t)
    (hocc : (∫⁻ t in Ioo (0 : Real) 1,
      ENNReal.ofReal (1/t) * ENNReal.ofReal (p t) ∂volume) < ⊤) :
    (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal (min T (r x)) ∂mu) < ⊤ := by
  sorry
