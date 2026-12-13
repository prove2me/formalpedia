-- Prove2me | Theorems.hex_fe.hex_68.Thm_HlibiciucLeahu2026_prop_5_2_local
-- name    : HlibiciucLeahu2026.prop_5_2_local
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:06:13.077922+00:00
-- url     : https://prove2.me/theorems/fe686327-519e-5655-9a89-a2fd689363d2
-- title:
--   Proposition 5.2: local recovery (5.9)
-- statement:
--   Where |A| ≥ η and ε < η², the magnitude error is at most ε/(η + sqrt(η² - ε)).
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Proposition 5.2, (5.9)

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem prop_5_2_local (D Dh ε η : ℝ) (hη : 0 < η) (hD : 4 * η ^ 2 ≤ D) (h : |Dh - D| ≤ 4 * ε)
    (hε : ε < η ^ 2) :
    |Real.sqrt (max Dh 0) / 2 - Real.sqrt D / 2| ≤ ε / (η + Real.sqrt (η ^ 2 - ε)) := by
  sorry

end HlibiciucLeahu2026
