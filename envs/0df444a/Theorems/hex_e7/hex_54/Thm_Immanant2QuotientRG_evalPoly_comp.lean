-- Prove2me | Theorems.hex_e7.hex_54.Thm_Immanant2QuotientRG_evalPoly_comp
-- name    : Immanant2QuotientRG.evalPoly_comp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:09:19.24177+00:00
-- url     : https://prove2.me/theorems/e754d79f-ea41-528b-9ebc-44182b21e1cf
-- title:
--   Eval Poly comp: Theorem 4 (POLYNOMIAL COMPOSITION & SHIFT SOUNDNESS): evalPoly (polyShift p s0) t = evalPoly p (t + s0)
-- statement:
--   Theorem 4 (POLYNOMIAL COMPOSITION & SHIFT SOUNDNESS): evalPoly (polyShift p s0) t = evalPoly p (t + s0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.evalPoly_comp` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L136-L143

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_comp (p q : List Int) (x : Int) :
    evalPoly (polyComp p q) x = evalPoly p (evalPoly q x) := by sorry
