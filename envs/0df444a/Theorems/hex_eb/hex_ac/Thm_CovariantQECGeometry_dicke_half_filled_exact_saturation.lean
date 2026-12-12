-- Prove2me | Theorems.hex_eb.hex_ac.Thm_CovariantQECGeometry_dicke_half_filled_exact_saturation
-- name    : CovariantQECGeometry.dicke_half_filled_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:48:43.244017+00:00
-- url     : https://prove2.me/theorems/ebacb8e2-2fd4-52bd-aa8c-9dbb70ff041d
-- title:
--   Dicke half filled exact saturation: 5. Half-filled Dicke exact saturation for all m >= 2, n = 2k + m:
-- statement:
--   5. Half-filled Dicke exact saturation for all m >= 2, n = 2k + m:
--       k + (k + m) = n gives exact equality a = b and 16*a*b = (n^2 - m^2)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.dicke_half_filled_exact_saturation` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L221-L228

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.dicke_half_filled_exact_saturation (k m : Int) :
    let n := 2 * k + m
    let a := (n - k) * (n - (k + m))
    let b := k * (k + m)
    a = b ∧ 4 * (a + b) = 2 * (n ^ 2 - m ^ 2) ∧ 16 * a * b = (n ^ 2 - m ^ 2) ^ 2 := by sorry
