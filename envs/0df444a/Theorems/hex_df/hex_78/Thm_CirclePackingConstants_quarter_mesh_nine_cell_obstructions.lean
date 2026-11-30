-- Prove2me | Theorems.hex_df.hex_78.Thm_CirclePackingConstants_quarter_mesh_nine_cell_obstructions
-- name    : CirclePackingConstants.quarter_mesh_nine_cell_obstructions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:46:30.137996+00:00
-- url     : https://prove2.me/theorems/df787603-8e65-5134-a3d8-b1f892a369a8
-- title:
--   Forbidden nine-cell patterns in the quarter-square packing mesh
-- statement:
--   Partition $[0,3840]^2$ into a $4\times4$ array of closed cells of side $960$. Assign an integer point to each marked cell. For the coordinate differences of each pair of marked points assume
--
--   $$1536^2 < (|\Delta x|+1)^2+(|\Delta y|+1)^2.$$
--
--   The occupied cells cannot contain any of the 44 listed placements of 6 forbidden 9-cell patterns, including their translated, rotated and reflected placements. The mask uses row-major order starting at the bottom left, with the least significant bit first. These exclusions constrain how many mutually separated points can lie in one quarter of the square in the 36-circle problem.
-- source:
--   Direct integer geometric certificates for the eleven-point packing bound.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem quarter_mesh_nine_cell_obstructions (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 5565) ≠ 5565) ∧ ((b &&& 11219) ≠ 11219)) ∧ (((b &&& 11869) ≠ 11869) ∧ (((b &&& 12763) ≠ 12763) ∧ ((b &&& 12959) ≠ 12959)))) ∧ ((((b &&& 13615) ≠ 13615) ∧ (((b &&& 15036) ≠ 15036) ∧ ((b &&& 15477) ≠ 15477))) ∧ (((b &&& 15708) ≠ 15708) ∧ (((b &&& 15794) ≠ 15794) ∧ ((b &&& 18347) ≠ 18347))))) ∧ (((((b &&& 19900) ≠ 19900) ∧ ((b &&& 22414) ≠ 22414)) ∧ (((b &&& 22467) ≠ 22467) ∧ (((b &&& 25303) ≠ 25303) ∧ ((b &&& 25790) ≠ 25790)))) ∧ ((((b &&& 27031) ≠ 27031) ∧ (((b &&& 27038) ≠ 27038) ∧ ((b &&& 29162) ≠ 29162))) ∧ (((b &&& 31126) ≠ 31126) ∧ (((b &&& 32038) ≠ 32038) ∧ ((b &&& 35547) ≠ 35547)))))) ∧ ((((((b &&& 44567) ≠ 44567) ∧ ((b &&& 44604) ≠ 44604)) ∧ (((b &&& 47732) ≠ 47732) ∧ (((b &&& 48403) ≠ 48403) ∧ ((b &&& 48552) ≠ 48552)))) ∧ ((((b &&& 50154) ≠ 50154) ∧ (((b &&& 50335) ≠ 50335) ∧ ((b &&& 50643) ≠ 50643))) ∧ (((b &&& 51389) ≠ 51389) ∧ (((b &&& 51791) ≠ 51791) ∧ ((b &&& 52131) ≠ 52131))))) ∧ (((((b &&& 52180) ≠ 52180) ∧ ((b &&& 54754) ≠ 54754)) ∧ (((b &&& 56145) ≠ 56145) ∧ (((b &&& 56204) ≠ 56204) ∧ ((b &&& 59509) ≠ 59509)))) ∧ ((((b &&& 59798) ≠ 59798) ∧ (((b &&& 60230) ≠ 60230) ∧ ((b &&& 62035) ≠ 62035))) ∧ (((b &&& 62636) ≠ 62636) ∧ (((b &&& 63779) ≠ 63779) ∧ ((b &&& 63820) ≠ 63820))))))) := by sorry
end CirclePackingConstants
