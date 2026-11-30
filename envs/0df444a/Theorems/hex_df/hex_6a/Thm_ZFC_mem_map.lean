-- Prove2me | Theorems.hex_df.hex_6a.Thm_ZFC_mem_map
-- name    : ZFC.mem_map
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T00:10:22.183156+00:00
-- url     : https://prove2.me/theorems/df6a17ac-ca43-5f49-b713-b02f279afca4
-- title:
--   Membership in the graph of a function
-- statement:
--   The graph $\mathrm{map}\ f\ x$ of a definable function $f$ on $x$ contains exactly the pairs $(z, f\,z)$ with $z \in x$: $y \in \mathrm{map}\ f\ x \leftrightarrow \exists z \in x,\ \mathrm{pair}\ z\ (f\,z) = y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L723

import Definitions.hex_4e.hex_f0.Def_ZFC_image_map

universe u

namespace ZFC

theorem mem_map {f : ZFC → ZFC} [Definable₁ f] {x y : ZFC} : y ∈ map f x ↔ ∃ z ∈ x, pair z (f z) = y := by sorry

end ZFC
