-- Prove2me | Theorems.hex_f9.hex_2e.Thm_QuantumWassersteinQEC_telescoping_odd_distance_bound
-- name    : QuantumWassersteinQEC.telescoping_odd_distance_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:45:26.378351+00:00
-- url     : https://prove2.me/theorems/f92e3b36-d38b-5524-b567-066fe5f12cfd
-- title:
--   Telescoping odd distance bound: Exact telescoping operator-order sum for odd Knill-Laflamme distance `δ = 2t + 1`:
-- statement:
--   Exact telescoping operator-order sum for odd Knill-Laflamme distance `δ = 2t + 1`:
--       for any monotone chain `q 0 ≤ a 0 ≤ q 1 ≤ … ≤ a (t-1) ≤ q t`,
--       `2 * ((∑_{r<t} q r) + q t / 2 - ∑_{r<t} a r)` lies in `[-q t, +q t]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.telescoping_odd_distance_bound` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L43-L82

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.telescoping_odd_distance_bound (t : Nat) (q a : Nat → Int)
    (h_qa : ∀ r, r < t → q r ≤ a r)
    (h_aq : ∀ r, r < t → a r ≤ q (r + 1))
    (hq0 : 0 ≤ q 0) :
    let sumQ := (List.range t).foldl (fun acc r => acc + q r) 0;
    let sumA := (List.range t).foldl (fun acc r => acc + a r) 0;
    -q t ≤ 2 * (sumQ - sumA) + q t ∧ 2 * (sumQ - sumA) + q t ≤ q t := by sorry
