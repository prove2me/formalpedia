-- Prove2me | Theorems.hex_f3.hex_37.Thm_d9NextRevenue_lipschitz_threshold
-- name    : d9NextRevenue_lipschitz_threshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-08T14:40:50.034246+00:00
-- url     : https://prove2.me/theorems/f3376b73-0901-4f1b-bccc-18134fd5ec57
-- title:
--   d9NextRevenue_lipschitz_threshold
-- statement:
--   Automatically extracted helper theorem d9NextRevenue_lipschitz_threshold from oversized parent candidate 639a9ddd266f53936178d3317e77837b9af301f510884d3a73751f7b41da8a07.
-- source:
--   candidate-decomposition:304a5ba4-c3fe-4878-9ae0-c209084c89c1:639a9ddd266f53936178d3317e77837b9af301f510884d3a73751f7b41da8a07

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Definitions.hex_e2.hex_dc.Def_d9ClippedSeats
import Theorems.hex_b0.hex_d6.Thm_d9ClippedSeats_increment_bounds
import Theorems.hex_42.hex_91.Thm_d9ResidualSeats_nonneg
import Definitions.hex_f6.hex_f2.Def_d9NextRevenue
import Theorems.hex_20.hex_42.Thm_d9NextRevenue_eq_clipped
open NestedSeatAlloc.IntPolicy

theorem d9NextRevenue_lipschitz_threshold
    (g : ℝ → ℝ) (u v x fare s L : ℝ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hg : ∀ a b, 0 ≤ a → 0 ≤ b → |g b - g a| ≤ L * |b - a|) :
    |d9NextRevenue g u x fare s - d9NextRevenue g v x fare s| ≤
      (|fare| + L) * |u - v| := by sorry
