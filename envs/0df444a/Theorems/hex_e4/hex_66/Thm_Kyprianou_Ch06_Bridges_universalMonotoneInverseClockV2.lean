-- Prove2me | Theorems.hex_e4.hex_66.Thm_Kyprianou_Ch06_Bridges_universalMonotoneInverseClockV2
-- name    : Kyprianou.Ch06.Bridges.universalMonotoneInverseClockV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:40:33.229908+00:00
-- url     : https://prove2.me/theorems/e4660ec0-ac9e-5e40-8f61-81987566848e
-- title:
--   Universally measurable inverse clock coordinates
-- statement:
--   The strict inverse and its left limit of any monotone clock can be recovered using universally measurable functions of the coordinate path and the local-time label.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Theorems.hex_bd.hex_48.Thm_Kyprianou_Ch06_Bridges_inverseClockDenseTimeRepresentationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.universalMonotoneInverseClockV2 :
    ∃ R A : (NNReal → NNReal) × NNReal → WithTop NNReal,
      Measurable R ∧ Measurable A ∧
      ∀ (l : NNReal → NNReal), Monotone l → ∀ s : NNReal,
        R (l,s) = excursionInverseClockV2 (fun t (_ : Unit) => l t) s () ∧
        A (l,s) = excursionInverseClockLeftV2 (fun t (_ : Unit) => l t) s () := by
  sorry
