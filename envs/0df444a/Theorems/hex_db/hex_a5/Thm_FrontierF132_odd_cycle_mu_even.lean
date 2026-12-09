-- Prove2me | Theorems.hex_db.hex_a5.Thm_FrontierF132_odd_cycle_mu_even
-- name    : FrontierF132.odd_cycle_mu_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T00:57:12.821782+00:00
-- url     : https://prove2.me/theorems/dba5d3b4-e191-5d47-af48-c9fe43e774a5
-- title:
--   Odd cycle mu even: 13. Odd cycle m(m+1) identity: m(m+1) is always even (divisible by 2)
-- statement:
--   13. Odd cycle m(m+1) identity: m(m+1) is always even (divisible by 2).
--       In particular 2 divides m*(m+1) for every Nat m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF132.odd_cycle_mu_even` from `src/lean/CycleTorusDistanceSNFCore.lean` (`ARR-2026-1QX6JK9YYX952ACV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Unimodular Reduction and Exact Integral Smith Normal Forms of Distance Matrices on Arbitrary Cycle Tori and Unified Tree-Cycle-Hamming Products", AIRR.SCIENCE record ARR-2026-1QX6JK9YYX952ACV, https://airr.science/papers/ARR-2026-1QX6JK9YYX952ACV/ â€” src/lean/CycleTorusDistanceSNFCore.lean#L129-L142

theorem FrontierF132.odd_cycle_mu_even (m : Nat) :
    2 ∣ m * (m + 1) := by sorry
