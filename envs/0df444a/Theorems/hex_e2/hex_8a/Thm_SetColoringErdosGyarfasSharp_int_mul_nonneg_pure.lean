-- Prove2me | Theorems.hex_e2.hex_8a.Thm_SetColoringErdosGyarfasSharp_int_mul_nonneg_pure
-- name    : SetColoringErdosGyarfasSharp.int_mul_nonneg_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:32:50.455649+00:00
-- url     : https://prove2.me/theorems/e28ac31c-7127-55ac-8ecb-1956eacc5519
-- title:
--   Int mul nonneg pure (ARR-2026-7XGSB2R0M69XZARR)
-- statement:
--   Formalized theorem `SetColoringErdosGyarfasSharp.int_mul_nonneg_pure` from **Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^(4) Families** (`ARR-2026-7XGSB2R0M69XZARR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SetColoringErdosGyarfasSharpComplete.lean` (`ARR-2026-7XGSB2R0M69XZARR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^", AIRR.SCIENCE record ARR-2026-7XGSB2R0M69XZARR, https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/ — lean/SetColoringErdosGyarfasSharpComplete.lean#L49-L61

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem SetColoringErdosGyarfasSharp.int_mul_nonneg_pure {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
