-- Prove2me | Theorems.hex_eb.hex_7c.Thm_Immanant2QuotientRG_evalPoly_mul
-- name    : Immanant2QuotientRG.evalPoly_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:08:58.287575+00:00
-- url     : https://prove2.me/theorems/eb7c5329-e7ff-569e-ab02-6809f674bc81
-- title:
--   Eval Poly mul: Theorem 3 (POLYNOMIAL MULTIPLICATION SOUNDNESS): evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x
-- statement:
--   Theorem 3 (POLYNOMIAL MULTIPLICATION SOUNDNESS): evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.evalPoly_mul` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L125-L134

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_mul (p q : List Int) (x : Int) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by sorry
