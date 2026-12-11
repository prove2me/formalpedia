-- Prove2me | Theorems.hex_e5.hex_99.Thm_MetricGraphVertexZetaSharp_star_laurent_identity_all_d_k
-- name    : MetricGraphVertexZetaSharp.star_laurent_identity_all_d_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:22:04.648174+00:00
-- url     : https://prove2.me/theorems/e59923d2-8132-54fe-99fb-ca2983c49f8c
-- title:
--   Star laurent identity all d k: Exact All-d, All-k Subdivided d-Star S_{d,k} (chi = +1, V_k = d*k + 1) Laurent Decomposition:
-- statement:
--   Exact All-d, All-k Subdivided d-Star S_{d,k} (chi = +1, V_k = d*k + 1) Laurent Decomposition:
--       d^2 * (d * k * (k + 1) * ((3*d - 2)*k + 2))
--         = (d^2*(3*d - 2)*k^2 + d*(3*d^2 - 3*d + 2)*k - (d - 1)*(d - 2)) * (d*k + 1)
--           + (d - 1)*(d - 2).
--       Dividing by 6 * d^2 * (d*k + 1) gives for ALL d >= 1, k >= 1:
--         zeta_{S_{d,k}}(1) = ((3d - 2)/6) k^2 + ((3d^2 - 3d + 2)/(6d)) k
--                             - (d - 1)(d - 2)/(6 d^2) + (d - 1)(d - 2)/(6 d^2 (d k + 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.star_laurent_identity_all_d_k` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L556-L656

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.star_laurent_identity_all_d_k (d k : Int) :
    d * d * (d * k * (k + 1) * ((3 * d - 2) * k + 2))
      = (d * d * (3 * d - 2) * (k * k) + d * (3 * d * d - 3 * d + 2) * k - (d - 1) * (d - 2))
          * (d * k + 1)
        + (d - 1) * (d - 2) := by sorry
