-- Prove2me | Theorems.hex_ff.hex_d2.Thm_CernyMarkovCore_cerny_singleton_boundary_zero
-- name    : CernyMarkovCore.cerny_singleton_boundary_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:33:54.642527+00:00
-- url     : https://prove2.me/theorems/ffd2dd49-20b1-5c43-9513-0ccce67acbab
-- title:
--   Cerny singleton boundary zero: Theorem 4: Singleton boundary condition Phi({0}; p) = 0 identically
-- statement:
--   Theorem 4: Singleton boundary condition Phi({0}; p) = 0 identically.
--       At S = {0}, rL = 0, rR = n - 1, wrap gap g = n, and cernyWrapPsi6 equals cernyFullNum6.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.cerny_singleton_boundary_zero` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L261-L274

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.cerny_singleton_boundary_zero (n p Q : Int) :
    cernyWrapPsi6 0 (n - 1) p Q = cernyFullNum6 n p Q := by sorry
