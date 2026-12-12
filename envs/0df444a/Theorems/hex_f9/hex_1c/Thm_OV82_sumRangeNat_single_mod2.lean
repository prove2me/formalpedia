-- Prove2me | Theorems.hex_f9.hex_1c.Thm_OV82_sumRangeNat_single_mod2
-- name    : OV82.sumRangeNat_single_mod2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:38:19.69209+00:00
-- url     : https://prove2.me/theorems/f91c27bc-6538-5b17-8d1e-d9e2e63f139e
-- title:
--   Sum Range Nat single mod2 (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRangeNat_single_mod2` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1072-L1089

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRangeNat_single_mod2 (f : Nat → Nat) (m idx : Nat)
    (hidx : idx ≤ m) (hother : ∀ j, j ≤ m → j ≠ idx → f j % 2 = 0) :
    sumRangeNat f m % 2 = f idx % 2 := by sorry
