-- Prove2me | Theorems.hex_f2.hex_d2.Thm_NevoPeevaHallEngine_finSum_add
-- name    : NevoPeevaHallEngine.finSum_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:50:49.664652+00:00
-- url     : https://prove2.me/theorems/f2d259d9-ecd6-5410-af29-152c1049f556
-- title:
--   Fin Sum add (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.finSum_add` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L118-L125

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.finSum_add :
    ∀ (n : Nat) (f g : Fin n → Int),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g := by sorry
