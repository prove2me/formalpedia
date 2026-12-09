-- Prove2me | Theorems.hex_dd.hex_9a.Thm_F139HammingRookBoxSNF_hamming_phi_factor
-- name    : F139HammingRookBoxSNF.hamming_phi_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:33:41.25937+00:00
-- url     : https://prove2.me/theorems/dd9a2886-485d-53ce-989a-758c751208da
-- title:
--   Hamming phi factor: 7. Exact Hamming H(d, q) distance Phi specialization: d*q^d - d*q^{d-1} = d*q^{d-1}*(q - 1)
-- statement:
--   7. Exact Hamming H(d, q) distance Phi specialization: d*q^d - d*q^{d-1} = d*q^{d-1}*(q - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.hamming_phi_factor` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L59-L65

theorem F139HammingRookBoxSNF.hamming_phi_factor (d q qdm1 : Int) :
    d * (qdm1 * q) - d * qdm1 = d * qdm1 * (q - 1) := by sorry
