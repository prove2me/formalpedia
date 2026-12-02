-- Prove2me | Theorems.hex_dd.hex_db.Thm_KumthekarGasarch2026_triangular
-- name    : KumthekarGasarch2026.triangular
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:03:26.906414+00:00
-- url     : https://prove2.me/theorems/dddb7eae-2b9b-5ad7-bbef-bced5b6aedda
-- title:
--   Section 5.4 (s = 3): triangular numbers
-- statement:
--   For $a\ge3$: $R_2\big(x-y=a\,\tfrac{z(z+1)}{2}\big)=a\,\tfrac{(a+1)(a+2)}{2}+6a+1$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 13, Section 5.4 with s = 3

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem triangular (a : ℕ) (ha : 3 ≤ a) :
    rado2 a (fun z => z * (z + 1) / 2) = a * ((a + 1) * (a + 2) / 2) + 6 * a + 1 := by sorry
end KumthekarGasarch2026
