-- Prove2me | Theorems.hex_e8.hex_20.Thm_LefebvreVariations_sphere_packing_constant_dim5_lower
-- name    : LefebvreVariations.sphere_packing_constant_dim5_lower
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:47:33.707363+00:00
-- url     : https://prove2.me/theorems/e820f259-4ba9-5a4d-9dac-46dde5f166a2
-- title:
--   Lefebvre's variations, No. 330 — on a theme by Conway and Sloane: on a theme by Conway and Sloane: the sphere-packing constant in dimension 5 is at least that of the D_5 lattice packing
-- statement:
--   Let $\Delta_{5}$ denote the sphere-packing constant of $\mathbb R^{5}$: the supremum, over all sets $C\subset\mathbb R^{5}$ whose points are pairwise at distance at least $2$ (so the unit balls centred at $C$ have disjoint interiors), of the upper density
--   $$
--   \limsup_{R\to\infty}\frac{\operatorname{vol}\Bigl(\bigcup_{x\in C}B(x,1)\cap B(0,R)\Bigr)}{\operatorname{vol}\bigl(B(0,R)\bigr)}.
--   $$
--   Then
--   $$
--   \Delta_{5}\;\ge\;\frac{\pi^2}{15\sqrt2}\;\approx\;0.4653.
--   $$
--
--   The densest known packing of $\mathbb R^{5}$ comes from the $D_5$ lattice, and the equality $\Delta_{5}=\frac{\pi^2}{15\sqrt2}$ is an open problem. The statement above is the lower half of that equality: it only asks for a packing of this density, not for the matching upper bound.
--
--   **Formalization Note** The statement uses the platform definition `spherePackingConstant` of `Def_TenChallenges_SpherePacking` (values in `ENNReal`) and reads `ENNReal.ofReal (π ^ 2 / (15 * √2)) ≤ spherePackingConstant 5`, that is, the parent's right-hand side with `=` weakened to `≥`.
--
--   **Why this is a variation.** Lower half only: this asserts Delta_5 >= 0.4653.. (the density of the D_5 lattice packing), while the parent SpherePackingBeyond.dim5_optimal asserts the equality Delta_5 = that value, so it also contains the matching upper bound over all packings, which is open and is not claimed here. The truth rests on the classical lattice density (MathWorld table, Conway-Sloane Chapter 1, the former read, the latter cited from memory), and the parent's formalization of packings and densities was checked to be the standard one. It is strictly weaker than the parent, and not a formal consequence of a proved platform theorem.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Densities of the densest lattice packings in dimensions 4 to 7 as printed in the table of E. W. Weisstein, 'Hypersphere Packing', MathWorld (https://mathworld.wolfram.com/HyperspherePacking.html), read on 27 Nov 2026: delta_5 = pi^2 sqrt2/30 (= pi^2/(15 sqrt2)), delta_6 = pi^3 sqrt3/144 (= pi^3/(48 sqrt3)), delta_7 = pi^3/105. The lattices are D_5, E_6, E_7 (J. H. Conway and N. J. A. Sloane, Sphere Packings, Lattices and Groups, Springer, Chapter 1; cited from memory, table and page not checked). The platform formalization of the parent (SpherePackingBeyond.dim{d}_optimal, definitions Def_TenChallenges_SpherePacking: unit packing = centres at pairwise distance >= 2, upper density = limsup of the filled fraction of B(0,R)) was read and is the standard notion.

import Mathlib
import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Definitions.hex_2c.hex_ad.Def_SpherePackingBeyond_D4

set_option autoImplicit false

namespace LefebvreVariations

/-- **Lower half of `Delta_5 = pi^2/(15 sqrt 2)`.** The `D_5` lattice packing reaches density `pi^2/(15 sqrt 2)` (Conway-Sloane; MathWorld table), so the sphere-packing constant of `R^5` is at least that. The parent also asserts the matching upper bound. -/
theorem sphere_packing_constant_dim5_lower :
    ENNReal.ofReal (Real.pi ^ 2 / (15 * Real.sqrt 2)) ≤ spherePackingConstant 5 := by
  sorry

end LefebvreVariations
