-- Prove2me | Theorems.hex_e4.hex_4c.Thm_CirclePackingConstants_thirty_six_mesh_half_strip_exclusion
-- name    : CirclePackingConstants.thirty_six_mesh_half_strip_exclusion
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T00:40:45.577838+00:00
-- url     : https://prove2.me/theorems/e44cf57e-bbbd-5578-8de0-4f3193c34b6c
-- title:
--   Excluding a point from four eighth-tiles in the 36-center mesh problem
-- statement:
--   On the integer square from 0 to 7680, place 36 labeled points. Assume that increasing each absolute coordinate difference by one makes every squared pair distance greater than 1536 squared. Every point then lies outside the closed rectangle with horizontal extent 1920 to 2880 and vertical extent 0 to 3840. Reflections and exchange of coordinates make this a sufficient finite exclusion for the 36-center square-packing certificate.
-- source:
--   https://prove2.me/theorems/72cc6f58-4399-4e21-a64d-d038e84a3afd

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem thirty_six_mesh_half_strip_exclusion
    (q : Fin 36 → Fin 7681 × Fin 7681)
    (hs : ∀ i j, i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1.val-((q j).1.val:ℤ)|+1)^2 +
                      (|(q i).2.val-((q j).2.val:ℤ)|+1)^2)
    (i : Fin 36) :
    ¬ (1920 ≤ (q i).1.val ∧ (q i).1.val ≤ 2880 ∧ (q i).2.val ≤ 3840) := by sorry
end CirclePackingConstants
