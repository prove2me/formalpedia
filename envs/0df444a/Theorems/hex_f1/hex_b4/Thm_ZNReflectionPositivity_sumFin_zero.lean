-- Prove2me | Theorems.hex_f1.hex_b4.Thm_ZNReflectionPositivity_sumFin_zero
-- name    : ZNReflectionPositivity.sumFin_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:18:32.74234+00:00
-- url     : https://prove2.me/theorems/f1b44d54-fb84-52c7-b85a-eb45315b4e7b
-- title:
--   Sum Fin zero (ARR-2026-10JJK0VCCS87VTQH)
-- statement:
--   Formalized theorem `ZNReflectionPositivity.sumFin_zero` from **A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance** (`ARR-2026-10JJK0VCCS87VTQH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L94-L97

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by sorry
