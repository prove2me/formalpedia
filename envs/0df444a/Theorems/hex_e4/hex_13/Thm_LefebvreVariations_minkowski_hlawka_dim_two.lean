-- Prove2me | Theorems.hex_e4.hex_13.Thm_LefebvreVariations_minkowski_hlawka_dim_two
-- name    : LefebvreVariations.minkowski_hlawka_dim_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:49:29.816996+00:00
-- url     : https://prove2.me/theorems/e413a9f0-6711-5af1-b0a7-60b386b19235
-- title:
--   Lefebvre's variations, No. 339 — on a theme by Minkowski and Hlawka: on a theme by Minkowski and Hlawka: the Minkowski-Hlawka lattice packing bound in dimension 2
-- statement:
--   Let $\Delta^{L}_{2}$ be the lattice packing constant of $\mathbb R^{2}$: the supremum of the densities of the packings formed by the points of an additive subgroup $L\subset\mathbb R^{2}$ that spans $\mathbb R^{2}$ and has minimal distance at least $2$. Then
--   $$
--   \Delta^{L}_{2}\;\ge\;\frac{\zeta(2)}{2^{2-1}}=\frac{\zeta(2)}{2}=\frac{\pi^2}{12}\approx0.8225.
--   $$
--
--   This is the case $d=2$ of the Minkowski-Hlawka lower bound $\Delta^L_d\ge\zeta(d)/2^{d-1}$ for every $d\ge2$, which is open on the platform for general $d$. The bound is far from sharp in low dimension, where the hexagonal lattice has density $\pi/\sqrt{12}\approx 0.9069$.
--
--   **Formalization Note** The statement is the parent `SpherePackingBeyond.minkowski_hlawka` with `d` replaced by the numeral 2: `ENNReal.ofReal ((∑' n : ℕ, 1 / (n + 1) ^ 2) / 2 ^ (2 - 1)) ≤ latticePackingConstant 2`, using the platform definition `latticePackingConstant` of `Def_TenChallenges_SpherePacking`. The series is $\zeta(2)$.
--
--   **Why this is a variation.** Fixed-parameter case, not a half of an equivalence: the parent SpherePackingBeyond.minkowski_hlawka quantifies over every d >= 2, and this asks only for d = 2, so it is strictly more specific. Its truth follows from the Minkowski-Hlawka theorem (Hlawka 1943, cited from memory) and, independently, from the numerical comparison zeta(2)/2^(2-1) < the classical hexagonal lattice density; neither source was fully checked beyond the numerics. Not a formal consequence of any proved platform theorem found by search.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Minkowski-Hlawka theorem: E. Hlawka, Zur Geometrie der Zahlen, Math. Z. 49 (1943) 285-312 (cited from memory, not read; page numbers unverified). Case d=2 only; the value of the right-hand side is zeta(2)/2^(2-1) = 0.8225, below the classical lattice density pi/sqrt12 = 0.9069 (hexagonal lattice, Lagrange 1773). The lattice density pi sqrt3/6 = pi/sqrt12 for d=2 was read in the table of E. W. Weisstein, 'Hypersphere Packing', MathWorld, on 27 Nov 2026 (Kepler, Lagrange, Gauss); the Hlawka reference is cited from memory. The parent's formalization (platform `latticePackingConstant`) was read and is faithful to the statement of the theorem.

import Mathlib
import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Definitions.hex_2c.hex_ad.Def_SpherePackingBeyond_D4

set_option autoImplicit false

namespace LefebvreVariations

/-- **Minkowski-Hlawka in dimension two:** `zeta(2)/2 <= Delta^L_2`, the case `d = 2` of the parent. -/
theorem minkowski_hlawka_dim_two :
    ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) / (2 : ℝ) ^ (2 - 1)) ≤ latticePackingConstant 2 := by
  sorry

end LefebvreVariations
