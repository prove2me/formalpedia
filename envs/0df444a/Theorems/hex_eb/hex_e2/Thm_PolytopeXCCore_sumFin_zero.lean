-- Prove2me | Theorems.hex_eb.hex_e2.Thm_PolytopeXCCore_sumFin_zero
-- name    : PolytopeXCCore.sumFin_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:31:55.714271+00:00
-- url     : https://prove2.me/theorems/ebe29e28-5e9e-5d52-93c5-34ab0e642384
-- title:
--   Sum Fin zero (ARR-2026-6F2FCZYGK691XS5S)
-- statement:
--   Formalized theorem `PolytopeXCCore.sumFin_zero` from **Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products** (`ARR-2026-6F2FCZYGK691XS5S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolytopeXCCore.lean` (`ARR-2026-6F2FCZYGK691XS5S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-6F2FCZYGK691XS5S, https://airr.science/papers/ARR-2026-6F2FCZYGK691XS5S/ (DOI: 10.5281/zenodo.24644613) â€” lean/PolytopeXCCore.lean#L15-L21

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S

open PolytopeXCCore

theorem PolytopeXCCore.sumFin_zero {r : Nat} (f : Fin r → Int) (h : ∀ k, f k = 0) : sumFin f = 0 := by sorry
