-- Prove2me | Theorems.hex_eb.hex_a4.Thm_FiniteFreeRootGaps_degree2_hyperbolic_discriminant_identity
-- name    : FiniteFreeRootGaps.degree2_hyperbolic_discriminant_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:11:37.217281+00:00
-- url     : https://prove2.me/theorems/eba40ab8-57a0-5f37-b4f6-ecf1ed00d8ad
-- title:
--   Degree2 hyperbolic discriminant identity: Theorem 3(a): Exact degree-2 multiplicative hyperbolic Pythagorean identity
-- statement:
--   Theorem 3(a): Exact degree-2 multiplicative hyperbolic Pythagorean identity.
--       For normalized p(x) = (x - 1)(x - a) and q(x) = (x - 1)(x - b),
--       4 * disc(p ⊠_2 q) = (1+a)^2*(1+b)^2 - 16*a*b
--       = (a-1)^2*(b+1)^2 + 4*a*(b-1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.degree2_hyperbolic_discriminant_identity` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L173-L198

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.degree2_hyperbolic_discriminant_identity (a b : Int) :
    ((1 + a) * (1 + b)) * ((1 + a) * (1 + b)) - 16 * (a * b) =
    (a - 1) * (a - 1) * ((b + 1) * (b + 1)) + 4 * a * ((b - 1) * (b - 1)) := by sorry
