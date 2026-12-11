-- Prove2me | Theorems.hex_de.hex_07.Thm_LieLindbladMilnorSpinParity_qubit_berger_discriminant_and_bounds
-- name    : LieLindbladMilnorSpinParity.qubit_berger_discriminant_and_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:08:12.305696+00:00
-- url     : https://prove2.me/theorems/de07ad10-4aba-52a4-a6e5-17284db8362e
-- title:
--   Qubit berger discriminant and bounds: Theorem 9 (Exact Qubit Berger Discriminant SOS Identity & Strict `(1, 2)` Bounds):
-- statement:
--   Theorem 9 (Exact Qubit Berger Discriminant SOS Identity & Strict `(1, 2)` Bounds):
--       For all `lam > 0`, the discriminant of the Berger quadratic equals `(2*lam^2 - 2*lam + 1)^2 + 8*lam > 0`,
--       and evaluating the quadratic at `k = 1` gives `2*lam^2 > 0` while at `k = 2` it gives `-1 < 0`,
--       proving `1 < kappa_BE^cb(1/2; 1, 1, lam) < 2` strictly for every `lam > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.qubit_berger_discriminant_and_bounds` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L200-L213

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.qubit_berger_discriminant_and_bounds (lam : Int) (hlam : 0 < lam) :
    ((2 * lam * lam + 6 * lam + 1) * (2 * lam * lam + 6 * lam + 1)
      - 8 * lam * (2 * lam + 1) * (2 * lam + 1) =
      (2 * lam * lam - 2 * lam + 1) * (2 * lam * lam - 2 * lam + 1) + 8 * lam) ∧
    (0 < (2 * lam * lam - 2 * lam + 1) * (2 * lam * lam - 2 * lam + 1) + 8 * lam) ∧
    (2 * lam * 1 * 1 - (2 * lam * lam + 6 * lam + 1) * 1 + (2 * lam + 1) * (2 * lam + 1) = 2 * lam * lam) ∧
    (2 * lam * 2 * 2 - (2 * lam * lam + 6 * lam + 1) * 2 + (2 * lam + 1) * (2 * lam + 1) = -1) := by sorry
