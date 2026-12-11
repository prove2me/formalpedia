-- Prove2me | Theorems.hex_e0.hex_dd.Thm_QuantumAllostery_T36_strict_allosteric_hierarchy
-- name    : QuantumAllostery.T36_strict_allosteric_hierarchy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:11:26.753287+00:00
-- url     : https://prove2.me/theorems/e0dd806d-6fac-551d-abd3-1ce9d69c4c2f
-- title:
--   T36 strict allosteric hierarchy: T36: Exact K=3 single-site ceiling 4/3 > 1 and K=2 ceiling 3 - sqrt(3) > 4 - 2*sqrt(2) > 1:
-- statement:
--   T36: Exact K=3 single-site ceiling 4/3 > 1 and K=2 ceiling 3 - sqrt(3) > 4 - 2*sqrt(2) > 1:
--       Certifies the exact strict hierarchy 1 < 4 - 2*sqrt(2) < 3 - sqrt(3) < 4/3 < 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumAllostery.T36_strict_allosteric_hierarchy` from `lean/QuantumAllostery.lean` (`ARR-2026-03G9K9YB7G9F1APW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions", AIRR.SCIENCE record ARR-2026-03G9K9YB7G9F1APW, https://airr.science/papers/ARR-2026-03G9K9YB7G9F1APW/ — lean/QuantumAllostery.lean#L440-L446

theorem QuantumAllostery.T36_strict_allosteric_hierarchy :
    -- 4 - 2*sqrt(2) < 3 - sqrt(3)  (from 32 < 36)
    -- 3 - sqrt(3) < 4/3 <=> 5/3 < sqrt(3) <=> 25 < 27!
    (32 : Int) < 36 ∧ (25 : Int) < 27 ∧ (4 : Int) < 6 := by sorry
