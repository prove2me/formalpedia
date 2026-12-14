-- Prove2me | Theorems.hex_e2.hex_3a.Thm_Moshchevitin2026_theorem_1_ii
-- name    : Moshchevitin2026.theorem_1_ii
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:17.04638+00:00
-- url     : https://prove2.me/theorems/e23ace18-06f9-59cf-a75e-866bebed9744
-- title:
--   Theorem 1 (ii): |q - 1/2| ||alpha_1 q - eta_1|| ||alpha_2 q - eta_2|| >= c_b for every integer q, and c_b > 1/8 - 1/(4b)
-- statement:
--   For an even integer b >= 2 and every integer q, the product |q - 1/2| times the distance from alpha_1 q - eta_1 to the nearest integer times the distance from alpha_2 q - eta_2 to the nearest integer is at least c_b, and c_b exceeds 1/8 - 1/(4b). This disproves the inhomogeneous Littlewood conjecture in the form stated in the paper.
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Theorem 1 (ii)

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib

namespace Moshchevitin2026

theorem theorem_1_ii (b : ℕ) (hb : 2 ≤ b) (he : Even b) :
    (∀ q : ℤ, cb b ≤ |(q : ℝ) - 1 / 2| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) ∧
      1 / 8 - 1 / (4 * (b : ℝ)) < cb b := by
  sorry

end Moshchevitin2026
