-- Prove2me | Theorems.hex_ef.hex_e5.Thm_MechanismStoppingDualityCore_qLeDec_false_iff
-- name    : MechanismStoppingDualityCore.qLeDec_false_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:00:33.702475+00:00
-- url     : https://prove2.me/theorems/efe5c788-3956-5102-8d70-fef32e3cf257
-- title:
--   Q Le Dec false iff (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qLeDec_false_iff` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L103-L104

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qLeDec_false_iff (a b : RatQ) : qLeDec a b = false ↔ qLt b a := by sorry
