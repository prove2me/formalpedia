-- Prove2me | Theorems.hex_ec.hex_5f.Thm_DistanceLaplacianCritical_multipartite_g1_div_d_dvd_N
-- name    : DistanceLaplacianCritical.multipartite_g1_div_d_dvd_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:03:32.414599+00:00
-- url     : https://prove2.me/theorems/ec5f4240-68a1-5abd-89c0-b63e931bd6b5
-- title:
--   Multipartite g1 div d dvd N: 2. Core multipartite SNF divisibility: (g1 / d) divides N whenever
-- statement:
--   2. Core multipartite SNF divisibility: (g1 / d) divides N whenever
--       g1 divides (1 + r) * N and d = Nat.gcd (1 + r) g1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianCritical.multipartite_g1_div_d_dvd_N` from `src/lean/DistanceLaplacianCriticalCore.lean` (`ARR-2026-38HH7J07FN9QWB4V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Distance Laplacian Critical Groups: Arbitrary Irregular Graph Joins, Complete Multipartite Smith Normal Forms, and Exact d-Dimensional Hamming and Hyp", AIRR.SCIENCE record ARR-2026-38HH7J07FN9QWB4V, https://airr.science/papers/ARR-2026-38HH7J07FN9QWB4V/ â€” src/lean/DistanceLaplacianCriticalCore.lean#L23-L58

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem DistanceLaplacianCritical.multipartite_g1_div_d_dvd_N (r N g1 : Nat)
    (hdvd : g1 ∣ (1 + r) * N) :
    (g1 / Nat.gcd (1 + r) g1) ∣ N := by sorry
