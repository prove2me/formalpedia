-- Prove2me | Theorems.hex_f5.hex_b5.Thm_SchurWeylQmc_qmc3_complete_bipartite_upper_bound_all_ab
-- name    : SchurWeylQmc.qmc3_complete_bipartite_upper_bound_all_ab
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:06:40.665686+00:00
-- url     : https://prove2.me/theorems/f5b5176f-1599-53ac-a092-d63b0827a5e4
-- title:
--   Qmc3 complete bipartite upper bound all ab: MASTER THEOREM (ALL `a >= b >= 0`): For EVERY 3-row partitions `mu |- a`, `nu |- b`,
-- statement:
--   MASTER THEOREM (ALL `a >= b >= 0`): For EVERY 3-row partitions `mu |- a`, `nu |- b`,
--       `lam |- a + b` (`a >= b`) satisfying `mu <= lam`, `nu <= lam`, and Weyl's bound
--       `l3 <= min(m2 + n2, m3 + n1)`, we have `2 * (c(mu) + c(nu) - c(lam)) <= 2 * a`!
--       Zero `sorry`, zero finite-size restriction — holds for ALL integers `a >= b >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_complete_bipartite_upper_bound_all_ab` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L246-L333

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_complete_bipartite_upper_bound_all_ab
    (m1 m2 m3 n1 n2 n3 l1 l2 l3 : Int)
    (hm : m1 ≥ m2 ∧ m2 ≥ m3 ∧ m3 ≥ 0)
    (hn : n1 ≥ n2 ∧ n2 ≥ n3 ∧ n3 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = m1 + m2 + m3 + n1 + n2 + n3)
    (hab : m1 + m2 + m3 ≥ n1 + n2 + n3)
    (hsub_m : m1 ≤ l1 ∧ m2 ≤ l2 ∧ m3 ≤ l3)
    (hsub_n : n1 ≤ l1 ∧ n2 ≤ l2 ∧ n3 ≤ l3)
    (hweyl : l3 ≤ m2 + n2 ∧ l3 ≤ m3 + n1) :
    qmc3Gain2 m1 m2 m3 n1 n2 n3 l1 l2 l3 ≤ 2 * (m1 + m2 + m3) := by sorry
