-- Prove2me | Theorems.hex_e0.hex_ec.Thm_NevoPeevaHallEngine_anyFin_eq_true_iff
-- name    : NevoPeevaHallEngine.anyFin_eq_true_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:50:37.557339+00:00
-- url     : https://prove2.me/theorems/e0ec9b96-f2b9-5f33-9d51-c53dba5203b9
-- title:
--   Any Fin eq true iff (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.anyFin_eq_true_iff` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L36-L56

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.anyFin_eq_true_iff :
    ∀ (n : Nat) (p : Fin n → Bool), anyFin n p = true ↔ ∃ i : Fin n, p i = true := by sorry
