-- Prove2me | Theorems.hex_f8.hex_15.Thm_QuantumEntanglementCatalysis_tail_convexity_jensen_split
-- name    : QuantumEntanglementCatalysis.tail_convexity_jensen_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:26:34.924516+00:00
-- url     : https://prove2.me/theorems/f8153f7c-3f1c-574d-bde8-fb43a1ae88d0
-- title:
--   Tail convexity jensen split: Theorem 1 (Thm 2.1a): Cleared-denominator discrete-convexity tail splits for k = 2:
-- statement:
--   Theorem 1 (Thm 2.1a): Cleared-denominator discrete-convexity tail splits for k = 2:
--       for sorted tail increments q4 <= q3 <= q2 <= q1, the canonical balanced splits
--       0 + 2 = 2*1, 1 + 3 = 2*2, and 2 + 4 = 2*3 obey f(b1) + f(b2) >= 2 * f(b),
--       illustrating the convexity mechanism behind E_{(m-1)k+1}(q x c) >= k * c_k * E_m(q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.tail_convexity_jensen_split` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L34-L46

theorem QuantumEntanglementCatalysis.tail_convexity_jensen_split (q1 q2 q3 q4 : Int)
    (h12 : q2 ≤ q1) (h23 : q3 ≤ q2) (h34 : q4 ≤ q3) :
    (0 + (q3 + q4)) - 2 * q4 = q3 - q4 ∧
    0 ≤ q3 - q4 ∧
    (q4 + (q2 + q3 + q4)) - 2 * (q3 + q4) = q2 - q3 ∧
    0 ≤ q2 - q3 ∧
    ((q3 + q4) + (q1 + q2 + q3 + q4)) - 2 * (q2 + q3 + q4) = q1 - q2 ∧
    0 ≤ q1 - q2 := by sorry
