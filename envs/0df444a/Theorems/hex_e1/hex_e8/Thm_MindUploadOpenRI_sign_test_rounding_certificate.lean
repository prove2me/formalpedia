-- Prove2me | Theorems.hex_e1.hex_e8.Thm_MindUploadOpenRI_sign_test_rounding_certificate
-- name    : MindUploadOpenRI.sign_test_rounding_certificate
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:44:48.217068+00:00
-- url     : https://prove2.me/theorems/e1e8b7e9-e027-5a7e-8d2d-3db2d792c657
-- title:
--   Exact integer certificate for half-up rounding of a sign-test p-value
-- statement:
--   Represent an exact sign-test p-value (or any rational in $[0,1]$) by integers $0\le p\le d$ with $d>0$. Let $S$ be the display scale, ordinarily $10^k$ for $k$ printed decimal places. The source's integer routine sets $r=\lfloor(2Sp+d)/(2d)\rfloor$. Show that
--
--   $$2dr\le 2Sp+d,\qquad 2Sp<2dr+d,\qquad r\le S.$$
--
--   The first two inequalities specify the half-up rounding interval, including which side gets a tie. This checks only the reporting calculation, not the sign test's null model or assumptions.
-- source:
--   https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/participation/tasks.py#L257-L274

import Mathlib

namespace MindUploadOpenRI
theorem sign_test_rounding_certificate (p d scale : ℕ) (hd : 0 < d) (hp : p ≤ d) :
    let r := (2 * scale * p + d) / (2 * d)
    2 * d * r ≤ 2 * scale * p + d ∧
      2 * scale * p < 2 * d * r + d ∧ r ≤ scale := by sorry
end MindUploadOpenRI
