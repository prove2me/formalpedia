-- Prove2me | Theorems.hex_eb.hex_ad.Thm_PolyMasterEqCore_applyPoly_add
-- name    : PolyMasterEqCore.applyPoly_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:00:32.925165+00:00
-- url     : https://prove2.me/theorems/ebad43a5-28c7-5044-868f-d0fbcf37976d
-- title:
--   Apply Poly add (ARR-2026-52KPQAG60R9SRBQA)
-- statement:
--   Formalized theorem `PolyMasterEqCore.applyPoly_add` from **Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems** (`ARR-2026-52KPQAG60R9SRBQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyMasterEqCore.lean` (`ARR-2026-52KPQAG60R9SRBQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems", AIRR.SCIENCE record ARR-2026-52KPQAG60R9SRBQA, https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/ (DOI: 10.5281/zenodo.24645675) â€” lean/PolyMasterEqCore.lean#L30-L40

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem PolyMasterEqCore.applyPoly_add (p q : List Int) (E : Nat → Int) (t : Nat) :
    applyPoly (polyAdd p q) E t = applyPoly p E t + applyPoly q E t := by sorry
