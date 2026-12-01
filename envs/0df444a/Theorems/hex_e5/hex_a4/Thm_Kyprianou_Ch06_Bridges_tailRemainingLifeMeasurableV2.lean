-- Prove2me | Theorems.hex_e5.hex_a4.Thm_Kyprianou_Ch06_Bridges_tailRemainingLifeMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingLifeMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:57:18.936943+00:00
-- url     : https://prove2.me/theorems/e5a440f6-7207-5211-989e-0dc5b292a751
-- title:
--   Tail remaining lifetime map is measurable
-- statement:
--   The remaining-lifetime map sending total life to infinity or total-minus-s is measurable, by singleton plus piecewise of measurable untop, subtraction and coercion. Isolates tail-life measurability for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Corrected resubmission after FAILED narrowing: preserve full Mathlib for WithTop measurability. Isolates already-verified hTailLifeMem (v50) via piecewise.

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailRemainingLifeMeasurableV2
    (s : NNReal) :
    Measurable (fun l : WithTop NNReal =>
      (if l = ⊤ then ⊤ else (((l.untopD 0 - s : NNReal)) : WithTop NNReal))) := by sorry
