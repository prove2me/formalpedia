-- Prove2me | Theorems.hex_f6.hex_c3.Thm_MetricGraphVertexZetaSharp_cd1_sign_classification
-- name    : MetricGraphVertexZetaSharp.cd1_sign_classification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:23:03.578196+00:00
-- url     : https://prove2.me/theorems/f6c354f8-7fbc-5b2b-be01-19b6a25ca1af
-- title:
--   Cd1 sign classification: Direct specialization at n = 1: c_d(1) = (8*(d - 1) - d^3) / (16 * d^2)
-- statement:
--   Direct specialization at n = 1: c_d(1) = (8*(d - 1) - d^3) / (16 * d^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.cd1_sign_classification` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L409-L424

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.cd1_sign_classification (d : Nat) (hd : d >= 1) :
    (d = 2 → 8 * (d - 1) = d * d * d) ∧
    (d ≠ 2 → 8 * (d - 1) < d * d * d) := by sorry
