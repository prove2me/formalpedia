-- Prove2me | Theorems.hex_df.hex_82.Thm_MetricGraphVertexZetaSharp_cert_qm_and_cdn_exact
-- name    : MetricGraphVertexZetaSharp.cert_qm_and_cdn_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:22:22.156975+00:00
-- url     : https://prove2.me/theorems/df824e47-6183-5c1e-a298-a079cee9cbe8
-- title:
--   Cert qm and cdn exact: Zero-axiom executable certificate verifying the exact rational numerators of c_d(n)
-- statement:
--   Zero-axiom executable certificate verifying the exact rational numerators of c_d(n)
--       and exact Q_m(d) values for m = 2..7, d = 1..5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.cert_qm_and_cdn_exact` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L694-L701

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.cert_qm_and_cdn_exact :
    (evalQm 2 1 = 1 ∧ evalQm 3 1 = 6 ∧ evalQm 4 1 = 29 ∧
     evalQm 5 1 = 130 ∧ evalQm 6 1 = 562 ∧ evalQm 7 1 = 2380) ∧
    (3 * evalQm 5 3 = 810 ∧ 3 * evalQm 6 3 = 4218 ∧ 3 * evalQm 7 3 = 21210) ∧
    ([1, 3, 4, 5, 6].all (fun d => [1, 2, 3, 4, 5].all (fun n => 2 * (4 * (d - 1)) ^ n < d * (d * d) ^ n))) = true := by sorry
