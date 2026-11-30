-- Prove2me | Theorems.hex_fa.hex_11.Thm_three_point_affine_repair_is_a_perfect_matching
-- name    : three_point_affine_repair_is_a_perfect_matching
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:29:15.039445+00:00
-- url     : https://prove2.me/theorems/fa11922d-ac3d-55eb-a537-c983ff231ed0
-- title:
--   Exactly 3,600 prescribed affine shells admit a three-point repair
-- statement:
--   With the six-point base {0,1,2,4,8,15} in F₂⁶, take two normalized outside pairs of the same nonzero difference in layers 16 and 32, and any three points in layer 48. Of the 8,400 normalized shells, exactly 3,600 admit a repair using three outside points. The three differences of the layer-48 triple must label a perfect matching of the base.
-- source:
--   Formalized research result, inventory entry P03-03.

import Definitions.hex_8d.hex_e0.Def_B66P0303
import Mathlib.Tactic.FinCases
open P0303

theorem three_point_affine_repair_is_a_perfect_matching : allShellLabels.length = 8400 ∧ matchingShellLabels.length = 3600 ∧ (∀ (d : Fin 15) (p : Triple), p∈thirdTriples → actualShellRepair (d.val+1) p=perfectMatching p) := by sorry
