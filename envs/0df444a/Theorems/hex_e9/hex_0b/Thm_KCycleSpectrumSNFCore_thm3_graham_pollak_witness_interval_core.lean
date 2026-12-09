-- Prove2me | Theorems.hex_e9.hex_0b.Thm_KCycleSpectrumSNFCore_thm3_graham_pollak_witness_interval_core
-- name    : KCycleSpectrumSNFCore.thm3_graham_pollak_witness_interval_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:43:32.744095+00:00
-- url     : https://prove2.me/theorems/e90b560c-72f9-58ed-84bf-2c7609d77dc5
-- title:
--   Thm3 graham pollak witness interval core: ! ### Theorem 3: Graham-Pollak Witness Interval Inequalities (Theorem 3.1 Core)
-- statement:
--   ! ### Theorem 3: Graham-Pollak Witness Interval Inequalities (Theorem 3.1 Core)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KCycleSpectrumSNFCore.thm3_graham_pollak_witness_interval_core` from `src/lean/KCycleSpectrumSNFCore.lean` (`ARR-2026-7F5A6A5WXB82Y85R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cy", AIRR.SCIENCE record ARR-2026-7F5A6A5WXB82Y85R, https://airr.science/papers/ARR-2026-7F5A6A5WXB82Y85R/ â€” src/lean/KCycleSpectrumSNFCore.lean#L179-L219

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem KCycleSpectrumSNFCore.thm3_graham_pollak_witness_interval_core (k m : Nat) :
    (k ≥ 5 → 2 * 2 * k < 3 * (2 * (k - 1)) ∧ 3 * k < 2 * 2 * k ∧
             2 * 2 * k + 2 < 3 * (2 * (k - 1)) ∧ 3 * k < 2 * 2 * k + 2) ∧
    (k ≥ 5 → 2 * 3 * k < 5 * (2 * (k - 1)) ∧ 5 * k < 2 * 3 * k ∧
             2 * 3 * k + 2 < 5 * (2 * (k - 1)) ∧ 5 * k < 2 * 3 * k + 2) ∧
    (k ≥ 5 → m ≥ 4 → 4 * (k - 1) < m * (k - 2) * 2) ∧
    (k ≥ 3 → 2 * 2 * k + 1 < 3 * (2 * k - 1) ∧ 3 * k < 2 * 2 * k + 1) ∧
    (k ≥ 3 → m ≥ 3 → 2 * m * k + 1 + 2 * (2 * k - 1) < 2 * m * (2 * k - 1)) := by sorry
