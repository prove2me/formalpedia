-- Prove2me | Theorems.hex_ec.hex_bf.Thm_FrontierF135_hamming_dist_even_parity
-- name    : FrontierF135.hamming_dist_even_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:26:19.734267+00:00
-- url     : https://prove2.me/theorems/ecbf7c40-ff11-59e4-b9c0-4c4a45ce1461
-- title:
--   Hamming dist even parity: 6. Halved distance bilinear relation: |u| + |v| - 2*(u . v) is even when |u| and |v| have equal parity
-- statement:
--   6. Halved distance bilinear relation: |u| + |v| - 2*(u . v) is even when |u| and |v| have equal parity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.hamming_dist_even_parity` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L61-L62

theorem FrontierF135.hamming_dist_even_parity (wu wv dotuv : Int) (hu : wu % 2 = 0) (hv : wv % 2 = 0) :
    (wu + wv - 2 * dotuv) % 2 = 0 := by sorry
