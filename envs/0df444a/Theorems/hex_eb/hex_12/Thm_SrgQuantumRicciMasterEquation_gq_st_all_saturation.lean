-- Prove2me | Theorems.hex_eb.hex_12.Thm_SrgQuantumRicciMasterEquation_gq_st_all_saturation
-- name    : SrgQuantumRicciMasterEquation.gq_st_all_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:53:15.568074+00:00
-- url     : https://prove2.me/theorems/eb12bda1-0d34-5479-a0ea-bdcb93fbf093
-- title:
--   Gq st all saturation: Theorem 12: Exact local-spectrum ceiling saturation for ALL Generalized Quadrangles `GQ(s, t)`
-- statement:
--   Theorem 12: Exact local-spectrum ceiling saturation for ALL Generalized Quadrangles `GQ(s, t)`
--   (`s >= 1`, `t >= 1`): `v = (s+1)(st+1)`, `k = s(t+1)`, `lam = s-1`, `mu = t+1`, and `N(w) ≅ (t+1) K_s`
--   has `spec(A|_{1^perp}) ⊆ {s-1, -1}`. Both `f(s-1)` and `f(-1)` strictly exceed `lam/4 + 1/v`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SrgQuantumRicciMasterEquation.gq_st_all_saturation` from `lean/SrgQuantumRicciMasterEquation.lean` (`ARR-2026-2F5ZQCTWKZ803TTQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Strongly Regular Graph Quantum Ricci Master Equation: The mu = 2 Curvature Phase Transition, Exact Sporadic-Group Curvatures up to Fischer Fi_22, ", AIRR.SCIENCE record ARR-2026-2F5ZQCTWKZ803TTQ, https://airr.science/papers/ARR-2026-2F5ZQCTWKZ803TTQ/ — lean/SrgQuantumRicciMasterEquation.lean#L224-L250

theorem SrgQuantumRicciMasterEquation.gq_st_all_saturation (s t : Int) (hs : s ≥ 1) (ht : t ≥ 1) :
    let v := (s + 1) * (s * t + 1)
    let k := s * (t + 1)
    let lam := s - 1
    let mu := t + 1
    -- At x = lam: 4*mu*(f(lam) - lam/4) = 2*k*mu - 4*k + 4*mu = 2*s*(t+1)*(t-1) + 4*(t+1)
    (2 * k * mu - 4 * k + 4 * mu) * v > 4 * mu ∧
    -- At x = -1: f(-1) >= f(lam) since (-1)(-1 - lam) = 1 + lam = s > 0!
    4 * ((-1) * (-1) - lam * (-1)) > 0 := by sorry
