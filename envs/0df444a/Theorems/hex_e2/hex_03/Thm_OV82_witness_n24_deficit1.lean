-- Prove2me | Theorems.hex_e2.hex_03.Thm_OV82_witness_n24_deficit1
-- name    : OV82.witness_n24_deficit1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:43.683048+00:00
-- url     : https://prove2.me/theorems/e2034c67-141d-5813-a71e-ac3551262e9f
-- title:
--   Witness n24 deficit1: Kernel verification of the first composite-`n+1` non-`3 ∣ (n+1)` witness at `n = 24` (`n+1 = 5^2`)
-- statement:
--   Kernel verification of the first composite-`n+1` non-`3 ∣ (n+1)` witness at `n = 24` (`n+1 = 5^2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.witness_n24_deficit1` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1637-L1639

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.witness_n24_deficit1 :
    checkRowMoment (pascalRow 24) 0 [3, 4, 7, 9, 10, 11, 12, 13, 14, 20] = true := by sorry
