-- Prove2me | Theorems.hex_ea.hex_8a.Thm_CernyMarkovCore_pairwise_adjacent_cerny_half
-- name    : CernyMarkovCore.pairwise_adjacent_cerny_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:34:43.670622+00:00
-- url     : https://prove2.me/theorems/ea8a29d7-492f-59b9-a39c-4680fd60841b
-- title:
--   Pairwise adjacent cerny half: Theorem 14: Exact pairwise expected coalescence time on Cerny C_n for S = {0, n - 1}
-- statement:
--   Theorem 14: Exact pairwise expected coalescence time on Cerny C_n for S = {0, n - 1}
--       at p = 1/2 (p = 1, Q = 2): cleared numerator equals 6 * (n-1)^2 * 2 / 4?
--       More precisely, cernyFullNum6 n 1 2 - binom3x6 n * 4 = 2 * (n-1)^2 * 3 (i.e. T({0, n-1}, 1/2) = 2*(n-1)^2!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CernyMarkovCore.pairwise_adjacent_cerny_half` from `src/lean/CernyMarkovCore.lean` (`ARR-2026-7FP3C6DJXT93YRKE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean#L662-L682

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem CernyMarkovCore.pairwise_adjacent_cerny_half (n : Int) :
    cernyFullNum6 n 1 2 - binom3x6 n * 2 * 2 = 6 * (n - 1) * (n - 1) := by sorry
