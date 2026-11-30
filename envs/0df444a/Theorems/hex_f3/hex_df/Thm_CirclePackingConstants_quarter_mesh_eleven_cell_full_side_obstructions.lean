-- Prove2me | Theorems.hex_f3.hex_df.Thm_CirclePackingConstants_quarter_mesh_eleven_cell_full_side_obstructions
-- name    : CirclePackingConstants.quarter_mesh_eleven_cell_full_side_obstructions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:19:59.659164+00:00
-- url     : https://prove2.me/theorems/f3df4e5e-084c-5ad2-887a-5a199beb8d68
-- title:
--   Complete boundary sides in the eleven-cell square packing obstructions
-- statement:
--   Consider the integer points in a quarter square $[0,3840]^2$ divided into a $4\times4$ grid of closed cells of side $960$. Assign one point to each occupied cell and assume $(|\Delta x|+1)^2+(|\Delta y|+1)^2>1536^2$ for every distinct pair. The occupied cells cannot contain any of the 40 listed eleven-cell configurations with a complete boundary side. These are the rotations and reflections of 5 canonical patterns. The masks are indexed by rows starting at the bottom left, least significant bit first.
-- source:
--   Geometric case of the eleven-point square packing bound.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem quarter_mesh_eleven_cell_full_side_obstructions (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 23515) ≠ 23515) ∧ ((b &&& 31327) ≠ 31327)) ∧ (((b &&& 44477) ≠ 44477) ∧ (((b &&& 46557) ≠ 46557) ∧ ((b &&& 46991) ≠ 46991)))) ∧ ((((b &&& 47549) ≠ 47549) ∧ ((b &&& 47711) ≠ 47711)) ∧ (((b &&& 47951) ≠ 47951) ∧ (((b &&& 48045) ≠ 48045) ∧ ((b &&& 48075) ≠ 48075))))) ∧ (((((b &&& 48315) ≠ 48315) ∧ ((b &&& 48317) ≠ 48317)) ∧ (((b &&& 48445) ≠ 48445) ∧ (((b &&& 48541) ≠ 48541) ∧ ((b &&& 48565) ≠ 48565)))) ∧ ((((b &&& 54235) ≠ 54235) ∧ ((b &&& 54237) ≠ 54237)) ∧ (((b &&& 54703) ≠ 54703) ∧ (((b &&& 55771) ≠ 55771) ∧ ((b &&& 55995) ≠ 55995)))))) ∧ ((((((b &&& 56219) ≠ 56219) ∧ ((b &&& 56267) ≠ 56267)) ∧ (((b &&& 56282) ≠ 56282) ∧ (((b &&& 56623) ≠ 56623) ∧ ((b &&& 56637) ≠ 56637)))) ∧ ((((b &&& 56667) ≠ 56667) ∧ ((b &&& 56863) ≠ 56863)) ∧ (((b &&& 58799) ≠ 58799) ∧ (((b &&& 61871) ≠ 61871) ∧ ((b &&& 61933) ≠ 61933))))) ∧ (((((b &&& 62173) ≠ 62173) ∧ ((b &&& 62651) ≠ 62651)) ∧ (((b &&& 62863) ≠ 62863) ∧ (((b &&& 62887) ≠ 62887) ∧ ((b &&& 62891) ≠ 62891)))) ∧ ((((b &&& 63583) ≠ 63583) ∧ ((b &&& 63611) ≠ 63611)) ∧ (((b &&& 64031) ≠ 64031) ∧ (((b &&& 64093) ≠ 64093) ∧ ((b &&& 64094) ≠ 64094))))))) := by sorry
end CirclePackingConstants
