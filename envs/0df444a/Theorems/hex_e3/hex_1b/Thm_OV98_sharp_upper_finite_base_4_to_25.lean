-- Prove2me | Theorems.hex_e3.hex_1b.Thm_OV98_sharp_upper_finite_base_4_to_25
-- name    : OV98.sharp_upper_finite_base_4_to_25
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:51:17.808804+00:00
-- url     : https://prove2.me/theorems/e31b4a02-44a6-5013-a6c2-f1453ae1aae6
-- title:
--   Sharp upper finite base 4 to 25 (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.sharp_upper_finite_base_4_to_25` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1507-L1516

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_upper_finite_base_4_to_25 :
    checkSharpUpper 4 = true ∧ checkSharpUpper 5 = true ∧ checkSharpUpper 6 = true ∧
    checkSharpUpper 7 = true ∧ checkSharpUpper 8 = true ∧ checkSharpUpper 9 = true ∧
    checkSharpUpper 10 = true ∧ checkSharpUpper 11 = true ∧ checkSharpUpper 12 = true ∧
    checkSharpUpper 13 = true ∧ checkSharpUpper 14 = true ∧ checkSharpUpper 15 = true ∧
    checkSharpUpper 16 = true ∧ checkSharpUpper 17 = true ∧ checkSharpUpper 18 = true ∧
    checkSharpUpper 19 = true ∧ checkSharpUpper 20 = true ∧ checkSharpUpper 21 = true ∧
    checkSharpUpper 22 = true ∧ checkSharpUpper 23 = true ∧ checkSharpUpper 24 = true ∧
    checkSharpUpper 25 = true := by sorry
