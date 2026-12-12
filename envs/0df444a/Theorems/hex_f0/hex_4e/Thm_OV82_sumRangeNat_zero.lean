-- Prove2me | Theorems.hex_f0.hex_4e.Thm_OV82_sumRangeNat_zero
-- name    : OV82.sumRangeNat_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:36:29.842705+00:00
-- url     : https://prove2.me/theorems/f04ef8b2-658c-581a-aca4-6987f8bfd314
-- title:
--   Sum Range Nat zero (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRangeNat_zero` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L182-L185

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRangeNat_zero (m : Nat) : sumRangeNat (fun _ => 0) m = 0 := by sorry
