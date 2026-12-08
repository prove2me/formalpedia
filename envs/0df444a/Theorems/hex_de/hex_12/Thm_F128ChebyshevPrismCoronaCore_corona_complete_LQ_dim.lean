-- Prove2me | Theorems.hex_de.hex_12.Thm_F128ChebyshevPrismCoronaCore_corona_complete_LQ_dim
-- name    : F128ChebyshevPrismCoronaCore.corona_complete_LQ_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:19:23.420096+00:00
-- url     : https://prove2.me/theorems/de1248b8-c095-5876-81ec-f20d80136d38
-- title:
--   Corona complete LQ dim: 5. Complete corona L/Q order decomposition for m >= 2: n + n*(m-2) + 2n = n*(m+1)
-- statement:
--   5. Complete corona L/Q order decomposition for m >= 2: n + n*(m-2) + 2n = n*(m+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.corona_complete_LQ_dim` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L52-L60

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.corona_complete_LQ_dim (n m : Nat) (hm : 2 <= m) :
    n + n * (m - 2) + 2 * n = n * (m + 1) := by sorry
