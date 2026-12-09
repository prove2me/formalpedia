-- Prove2me | Theorems.hex_f8.hex_4b.Thm_PolytopeDiameterCore_strict_convex_corner_enclosure
-- name    : PolytopeDiameterCore.strict_convex_corner_enclosure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:01:07.302455+00:00
-- url     : https://prove2.me/theorems/f84ba151-c9cb-5568-8498-c218e26cc3ba
-- title:
--   Strict convex corner enclosure: Theorem 4 (Universal Strict Convex-Corner Combination Enclosure):
-- statement:
--   Theorem 4 (Universal Strict Convex-Corner Combination Enclosure):
--       For ALL integers a < c and strictly positive weights u > 0, v > 0, the cleared-denominator
--       convex combination u*a + v*c lies strictly between (u + v)*a and (u + v)*c!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolytopeDiameterCore.strict_convex_corner_enclosure` from `lean/PolytopeDiameterCore.lean` (`ARR-2026-3YQHMT7VSV82FRE5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter", AIRR.SCIENCE record ARR-2026-3YQHMT7VSV82FRE5, https://airr.science/papers/ARR-2026-3YQHMT7VSV82FRE5/ (DOI: 10.5281/zenodo.24651627) â€” lean/PolytopeDiameterCore.lean#L94-L103

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem PolytopeDiameterCore.strict_convex_corner_enclosure (a c u v : Int) (hac : a < c) (hu : 0 < u) (hv : 0 < v) :
    (u + v) * a < u * a + v * c ∧ u * a + v * c < (u + v) * c := by sorry
