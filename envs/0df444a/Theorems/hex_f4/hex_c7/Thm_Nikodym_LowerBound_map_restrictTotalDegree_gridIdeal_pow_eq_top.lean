-- Prove2me | Theorems.hex_f4.hex_c7.Thm_Nikodym_LowerBound_map_restrictTotalDegree_gridIdeal_pow_eq_top
-- name    : Nikodym.LowerBound.map_restrictTotalDegree_gridIdeal_pow_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:03:10.291077+00:00
-- url     : https://prove2.me/theorems/f4c7707f-dbfe-5dd7-bd08-af6367a43182
-- title:
--   Lower Bound: map restrict Total Degree grid Ideal pow eq top
-- statement:
--   Blueprint G01, packaged: the `K`-linear map `P_{d, ≤ U} → P_d ⧸ J ^ r` induced by the quotient
--   map is surjective, where `U = q (r - 1) + d (q - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L236-L246
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Reduction.lean#L236-L246

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}

theorem Nikodym.LowerBound.map_restrictTotalDegree_gridIdeal_pow_eq_top (hg : ∀ i, (g i).Monic)
    (hdeg : ∀ i, (g i).natDegree = q) (hq : 1 ≤ q) (r : ℕ) :
    (restrictTotalDegree (Fin d) K (q * (r - 1) + d * (q - 1))).map
      (Ideal.Quotient.mkₐ K (gridIdeal g ^ r)).toLinearMap = ⊤ := by sorry
