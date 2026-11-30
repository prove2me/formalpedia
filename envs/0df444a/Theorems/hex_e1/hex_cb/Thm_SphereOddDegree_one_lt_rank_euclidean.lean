-- Prove2me | Theorems.hex_e1.hex_cb.Thm_SphereOddDegree_one_lt_rank_euclidean
-- name    : SphereOddDegree.one_lt_rank_euclidean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:11:53.355793+00:00
-- url     : https://prove2.me/theorems/e1cb5489-a4ab-513b-b260-5d95da4a6fde
-- title:
--   Sphere Odd Degree: one lt rank euclidean
-- statement:
--   For `n ≥ 1`, the ambient Euclidean space `ℝ^{n+1}` of `S^n` has rank `> 1`,
--   the hypothesis of `isPathConnected_sphere`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L47-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L47-L51

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.one_lt_rank_euclidean (n : ℕ) (hn : 1 ≤ n) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by sorry
