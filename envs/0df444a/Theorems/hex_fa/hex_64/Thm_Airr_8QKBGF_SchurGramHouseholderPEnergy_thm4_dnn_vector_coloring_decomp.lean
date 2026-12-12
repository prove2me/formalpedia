-- Prove2me | Theorems.hex_fa.hex_64.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm4_dnn_vector_coloring_decomp
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:53:27.660024+00:00
-- url     : https://prove2.me/theorems/fa64b0bc-473b-5234-a055-f3fdb9037aff
-- title:
--   Thm4 dnn vector coloring decomp: **Theorem 4(c) (Exact Doubly Nonnegative Decomposition for Vector Coloring — Fully Homogenized):**
-- statement:
--   **Theorem 4(c) (Exact Doubly Nonnegative Decomposition for Vector Coloring — Fully Homogenized):**
--   For any rational `t = N/D > 1` (`0 < D < N`) and rational Gram entries `m/Q` (`0 < Q`),
--   with `(N - D) * M_edge ≤ -D * Q` (i.e., `M_{ij} ≤ -1/(t-1)`) and `M_nonedge ≤ Q` (i.e., `M_{ij} ≤ 1`):
--   1. Diagonal entry: `(N - D) * Q - (N - D) * Q = 0`.
--   2. Edge entry: `0 ≤ (N - D) * Q - N * Q - (N - D) * M_edge`.
--   3. Non-edge entry: `0 ≤ (N - D) * Q - (N - D) * M_nonedge`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L705-L727

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp (N D Q M_edge M_nonedge : Int)
    (_hD : 0 < D) (hDN : D < N) (hQ : 0 < Q)
    (hedge : (N - D) * M_edge ≤ -D * Q)
    (hnon : M_nonedge ≤ Q) :
    (N - D) * Q - (N - D) * Q = 0 ∧
    0 ≤ (N - D) * Q - N * Q - (N - D) * M_edge ∧
    0 ≤ (N - D) * Q - (N - D) * M_nonedge := by sorry
