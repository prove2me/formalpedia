-- Prove2me | Theorems.hex_fd.hex_bb.Thm_Immanant2QuotientRG_evalPoly_add
-- name    : Immanant2QuotientRG.evalPoly_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:06:20.273088+00:00
-- url     : https://prove2.me/theorems/fdbbe82d-ef33-58d7-95e8-ada8214f45e3
-- title:
--   Eval Poly add: Theorem 2 (POLYNOMIAL ADDITION SOUNDNESS): evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x
-- statement:
--   Theorem 2 (POLYNOMIAL ADDITION SOUNDNESS): evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.evalPoly_add` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L113-L123

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_add (p q : List Int) (x : Int) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by sorry
