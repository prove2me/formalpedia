-- Prove2me | Theorems.hex_e4.hex_e6.Thm_Nikodym_LowerBound_map_lineRes_restrictTotalDegree
-- name    : Nikodym.LowerBound.map_lineRes_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:45:50.904304+00:00
-- url     : https://prove2.me/theorems/e4e6ff14-d498-54dc-8378-925d9158f8d8
-- title:
--   Lower Bound: map line Res restrict Total Degree
-- statement:
--   Blueprint F04: for `v ≠ 0`, `res_{b,v} (P_{d,≤t}) = K[T]_{<t+1}`: the powers `T ^ j`, `j ≤ t`,
--   are the images of `lineParam b v i ^ j`, which have total degree at most `j`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L182-L199
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L182-L199

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.map_lineRes_restrictTotalDegree {v : Fin d → K} (hv : v ≠ 0) (t : ℕ) :
    (restrictTotalDegree (Fin d) K t).map (lineRes b v).toLinearMap =
      Polynomial.degreeLT K (t + 1) := by sorry
