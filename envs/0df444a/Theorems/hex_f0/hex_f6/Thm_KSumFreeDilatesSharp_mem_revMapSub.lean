-- Prove2me | Theorems.hex_f0.hex_f6.Thm_KSumFreeDilatesSharp_mem_revMapSub
-- name    : KSumFreeDilatesSharp.mem_revMapSub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:18:14.698401+00:00
-- url     : https://prove2.me/theorems/f0f63ae5-8f3d-567b-b8c4-4c51a496eb1e
-- title:
--   Mem rev Map Sub (ARR-2026-57BP7YTQM8956TRP)
-- statement:
--   Formalized theorem `KSumFreeDilatesSharp.mem_revMapSub` from **Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Continuous 3-Sum-Free Sets, and Machine-Certified Audit of Hegarty-Ognissanti** (`ARR-2026-57BP7YTQM8956TRP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L317-L338

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.mem_revMapSub (twoS : Nat) (z : Nat) : ∀ (xs : List Nat),
    z ∈ revMapSub twoS xs ↔ ∃ b, b ∈ xs ∧ z = twoS - b := by sorry
