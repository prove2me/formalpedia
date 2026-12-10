-- Prove2me | Theorems.hex_fc.hex_47.Thm_BassanSimonSkermanSpiro2026_small_max_degree_constants
-- name    : BassanSimonSkermanSpiro2026.small_max_degree_constants
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:43:17.927828+00:00
-- url     : https://prove2.me/theorems/fc4731e8-b823-5228-b0cd-06899647a14c
-- title:
--   Proof of Proposition 3.4: the constants
-- statement:
--   With eta = eps^2/10^7, gamma = eps/100 and r = eps/4: 8 eta/gamma^2 + 2 eta/r^2 = 8/1000 + 32/10^7 < 1, and 16/(gamma eta^2) = 1.6 * 10^17 eps^-5.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Proof of Proposition 3.4

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem small_max_degree_constants (ε : ℝ) (hε : 0 < ε) :
    8 * (ε ^ 2 / 10 ^ 7) / (ε / 100) ^ 2 + 2 * (ε ^ 2 / 10 ^ 7) / (ε / 4) ^ 2 =
        8 / 1000 + 32 / 10 ^ 7 ∧
      8 / 1000 + 32 / 10 ^ 7 < (1 : ℝ) ∧
      16 / ((ε / 100) * (ε ^ 2 / 10 ^ 7) ^ 2) = 1.6 * 10 ^ 17 * ε⁻¹ ^ 5 := by sorry

end BassanSimonSkermanSpiro2026
