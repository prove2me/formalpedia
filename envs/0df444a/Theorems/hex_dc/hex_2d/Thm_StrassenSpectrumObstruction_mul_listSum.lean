-- Prove2me | Theorems.hex_dc.hex_2d.Thm_StrassenSpectrumObstruction_mul_listSum
-- name    : StrassenSpectrumObstruction.mul_listSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:38:45.151594+00:00
-- url     : https://prove2.me/theorems/dc2dad5e-7640-5a80-b9b1-726d5d23e3e9
-- title:
--   Mul list Sum (ARR-2026-3777A0KH3T81X8ZP)
-- statement:
--   Formalized theorem `StrassenSpectrumObstruction.mul_listSum` from **Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation** (`ARR-2026-3777A0KH3T81X8ZP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L66-L73

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.mul_listSum {S : Type} (R : StrassenSemiring S) (a : S) :
    ∀ (ys : List S), R.mul a (listSum R ys) = listSum R (ys.map (R.mul a)) := by sorry
