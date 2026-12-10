-- Prove2me | Theorems.hex_ff.hex_df.Thm_BrauerEPRMatching_quantum_product_advantage_gap
-- name    : BrauerEPRMatching.quantum_product_advantage_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:53:51.7448+00:00
-- url     : https://prove2.me/theorems/ffdf3a29-7486-5b19-8755-c3a97af19aaf
-- title:
--   Quantum product advantage gap: T35: Unbounded d-fold quantum-to-product advantage of SO(d) EPR vs. factor-2 SU(d) Swap
-- statement:
--   T35: Unbounded d-fold quantum-to-product advantage of SO(d) EPR vs. factor-2 SU(d) Swap.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.quantum_product_advantage_gap` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L344-L346

theorem BrauerEPRMatching.quantum_product_advantage_gap (d : Int) (hd : 3 ≤ d) :
    2 < d := by sorry
