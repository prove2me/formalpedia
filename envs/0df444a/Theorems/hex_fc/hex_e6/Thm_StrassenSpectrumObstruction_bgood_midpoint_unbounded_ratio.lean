-- Prove2me | Theorems.hex_fc.hex_e6.Thm_StrassenSpectrumObstruction_bgood_midpoint_unbounded_ratio
-- name    : StrassenSpectrumObstruction.bgood_midpoint_unbounded_ratio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:40:41.669139+00:00
-- url     : https://prove2.me/theorems/fce6d3e1-5470-5104-83ba-9876e9cfda22
-- title:
--   Bgood midpoint unbounded ratio: Theorem 4.2b (Root-free midpoint `t = 1/2` divergence certificate for `a^{(2r)}`)
-- statement:
--   Theorem 4.2b (Root-free midpoint `t = 1/2` divergence certificate for `a^{(2r)}`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.bgood_midpoint_unbounded_ratio` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L536-L569

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.bgood_midpoint_unbounded_ratio (r K : Nat) (hr : 1 ≤ r) :
    ((2 * r + 1 : Int) ^ 2 - 8 * (r : Int) = (2 * r - 1 : Int) ^ 2) ∧
    (8 * (r : Int) < (2 * r + 1 : Int) ^ 2) ∧
    (2 * K * K ≤ r → (K : Int) ^ 2 * (8 * (r : Int)) < (2 * r + 1 : Int) ^ 2) := by sorry
