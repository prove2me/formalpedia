-- Prove2me | Theorems.hex_e3.hex_ea.Thm_LieLindbladMilnorSpinParity_sun_fund_cartan_free_survival_and_jump
-- name    : LieLindbladMilnorSpinParity.sun_fund_cartan_free_survival_and_jump
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:07:54.232651+00:00
-- url     : https://prove2.me/theorems/e3ea6b7d-1fbf-5afa-a421-b626ff804cac
-- title:
--   Sun fund cartan free survival and jump: Theorem 12 (Exact All-`N` Cartan-Free Sub-Riemannian Survival Law `N/2 - 1 + 2/N > 0`):
-- statement:
--   Theorem 12 (Exact All-`N` Cartan-Free Sub-Riemannian Survival Law `N/2 - 1 + 2/N > 0`):
--       For every `N >= 2`, `N^2 - 2*N + 4 = (N - 1)^2 + 3 >= 4 > 0` and the exact Cartan jump
--       `(N/2 + 1/N) - (N/2 - 1 + 2/N)` equals `(N - 1)/N = 1 - 1/N`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LieLindbladMilnorSpinParity.sun_fund_cartan_free_survival_and_jump` from `lean/LieLindbladMilnorSpinParity.lean` (`ARR-2026-7E41QKWH3P83BB30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean#L242-L253

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem LieLindbladMilnorSpinParity.sun_fund_cartan_free_survival_and_jump (N : Int) (hN : 2 ≤ N) :
    (N * N - 2 * N + 4 = (N - 1) * (N - 1) + 3) ∧
    (4 ≤ N * N - 2 * N + 4) ∧
    ((N * N + 2) - (N * N - 2 * N + 4) = 2 * (N - 1)) := by sorry
