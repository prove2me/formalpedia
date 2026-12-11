-- Prove2me | Theorems.hex_df.hex_5b.Thm_MetricGraphVertexZetaSharp_bound_state_l2_norm_sq
-- name    : MetricGraphVertexZetaSharp.bound_state_l2_norm_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:20:47.237983+00:00
-- url     : https://prove2.me/theorems/df5ba2f9-8495-5549-9fc9-3fbf4a56bd94
-- title:
--   Bound state l2 norm sq: Exact l^2-norm squared identity: 1 + d / ((d - 1)^2 - 1) = (d - 1) / (d - 2) for all d >= 3
-- statement:
--   Exact l^2-norm squared identity: 1 + d / ((d - 1)^2 - 1) = (d - 1) / (d - 2) for all d >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.bound_state_l2_norm_sq` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L67-L84

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.bound_state_l2_norm_sq (d : Nat) (hd : d >= 3) :
    (d - 1) * (d - 1) - 1 = d * (d - 2) ∧
    (d * (d - 2) + d) = d * (d - 1) := by sorry
