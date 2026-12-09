-- Prove2me | Theorems.hex_f5.hex_81.Thm_DynamicDiameterCore_anchor_factor_two_diameter
-- name    : DynamicDiameterCore.anchor_factor_two_diameter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:36:59.736657+00:00
-- url     : https://prove2.me/theorems/f5818929-1f86-5a33-93c8-9ffa5c3ec33c
-- title:
--   Anchor factor two diameter: Theorem 1 (Universal Factor-2 Diameter Approximation from Any Anchor Point):
-- statement:
--   Theorem 1 (Universal Factor-2 Diameter Approximation from Any Anchor Point):
--       For ANY point type X, ANY symmetric distance function dist : X -> X -> Int obeying
--       the triangle inequality dist(x, y) <= dist(x, p) + dist(p, y), ANY anchor p : X,
--       and ANY radius bound R (dist(p, x) <= R for all x in S):
--         dist(x, y) <= 2 * R for ALL x, y in S!
--       Hence max_{x in S} dist(p, x) <= diam(S) <= 2 * max_{x in S} dist(p, x) universally!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DynamicDiameterCore.anchor_factor_two_diameter` from `lean/DynamicDiameterCore.lean` (`ARR-2026-2ARNEBQZT19X0R7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams", AIRR.SCIENCE record ARR-2026-2ARNEBQZT19X0R7E, https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/ (DOI: 10.5281/zenodo.24645657) â€” lean/DynamicDiameterCore.lean#L12-L28

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem DynamicDiameterCore.anchor_factor_two_diameter {X : Type} (dist : X → X → Int) (S : X → Prop)
    (hsym : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (p : X) (R : Int) (hR : ∀ x, S x → dist p x ≤ R) :
    ∀ x y, S x → S y → dist x y ≤ 2 * R := by sorry
