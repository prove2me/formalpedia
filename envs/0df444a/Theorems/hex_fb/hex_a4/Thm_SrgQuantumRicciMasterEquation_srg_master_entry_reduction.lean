-- Prove2me | Theorems.hex_fb.hex_a4.Thm_SrgQuantumRicciMasterEquation_srg_master_entry_reduction
-- name    : SrgQuantumRicciMasterEquation.srg_master_entry_reduction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:51:44.035349+00:00
-- url     : https://prove2.me/theorems/fba43736-2490-5481-b689-6337a4d9bfd8
-- title:
--   Srg master entry reduction: Theorem 1: Entry-by-entry exactness of the Universal SRG Master Equation
-- statement:
--   Theorem 1: Entry-by-entry exactness of the Universal SRG Master Equation.
--   For any `srg(v, k, lam, mu)` (`mu >= 1`), multiplying by `4 * mu` confirms that
--   `M_bare - Q_2hop` equals `(1/mu)(A^2 - lam*A) + ((2k + lam)/4 - k/mu + 1)*I + (1/mu - 1/2)*J`
--   on diagonal (`A^2_{uu} = lam`), adjacent (`A^2_{uv} = a1`), and non-adjacent (`A^2_{uv} = a2`) entries.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SrgQuantumRicciMasterEquation.srg_master_entry_reduction` from `lean/SrgQuantumRicciMasterEquation.lean` (`ARR-2026-2F5ZQCTWKZ803TTQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Strongly Regular Graph Quantum Ricci Master Equation: The mu = 2 Curvature Phase Transition, Exact Sporadic-Group Curvatures up to Fischer Fi_22, ", AIRR.SCIENCE record ARR-2026-2F5ZQCTWKZ803TTQ, https://airr.science/papers/ARR-2026-2F5ZQCTWKZ803TTQ/ — lean/SrgQuantumRicciMasterEquation.lean#L37-L49

theorem SrgQuantumRicciMasterEquation.srg_master_entry_reduction (k lam mu a1 a2 : Int) :
    -- 1. Diagonal: bare = (2 + 2k + lam)/4, q2 = (k - 1 - lam)/mu
    (2 + 2 * k + lam) * mu - 4 * (k - 1 - lam)
      = 4 * lam + (2 * k + lam) * mu - 4 * k + 4 * mu + 4 - 2 * mu ∧
    -- 2. Adjacent: bare = -1/2, q2 = (lam - 1 - a1)/mu
    (-2) * mu - 4 * (lam - 1 - a1) = 4 * (a1 - lam) + 4 - 2 * mu ∧
    -- 3. Non-adjacent: bare = +1/2, q2 = (mu - 1 - a2)/mu
    2 * mu - 4 * (mu - 1 - a2) = 4 * a2 + 4 - 2 * mu := by sorry
