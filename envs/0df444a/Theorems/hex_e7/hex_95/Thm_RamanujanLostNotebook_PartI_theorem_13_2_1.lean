-- Prove2me | Theorems.hex_e7.hex_95.Thm_RamanujanLostNotebook_PartI_theorem_13_2_1
-- name    : RamanujanLostNotebook.PartI.theorem_13_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:24.575926+00:00
-- url     : https://prove2.me/theorems/e79566af-9441-47a9-a652-9ed39c4e7a32
-- title:
--   Alternating signs on the Stieltjes grid
-- statement:
--   For 0<q<1/4 and 0≤i≤n, (-1)^i K_n(-q^(-2i-1)) is positive.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.2.1, p. 287.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K

namespace RamanujanLostNotebook.PartI
theorem theorem_13_2_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : i ≤ n) :
    0 < ((-1 : ℂ) ^ i * ch13K (q : ℂ) n ((-(q ^ (2 * i + 1))⁻¹ : ℝ) : ℂ)).re := by sorry
end RamanujanLostNotebook.PartI
