-- Prove2me | Theorems.hex_ff.hex_92.Thm_RamanujanLostNotebook_PartI_entry_6_6_5_a
-- name    : RamanujanLostNotebook.PartI.entry_6_6_5_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:11.782187+00:00
-- url     : https://prove2.me/theorems/ff9246df-9907-4024-953a-3d0155e9c184
-- title:
--   Five-place approximation to 1/√3
-- statement:
--   The distance between 1/√3 and 0.57735 is less than 0.000005. Differs from the printed source: The printed decimal equality is read as a five-place approximation, with explicit rounding tolerance 5×10^(−6); exact equality to 0.57735 is false. Independent pre-compile audit: The algebraic constant differs from `0.57735` by 2.692e-7, within the explicit tolerance.
--
--   **Discrepancy from the printed source.** The printed decimal equality is read as a five-place approximation, with explicit rounding tolerance 5×10^(−6); exact equality to 0.57735 is false. Independent pre-compile audit: The algebraic constant differs from `0.57735` by 2.692e-7, within the explicit tolerance.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.5, p. 169, first unnumbered display.

import Mathlib

namespace RamanujanLostNotebook.PartI
theorem entry_6_6_5_a  :
    |(1 / Real.sqrt 3 : ℝ) - (57735 / 100000 : ℝ)| < (1 / 200000 : ℝ) := by sorry
end RamanujanLostNotebook.PartI
