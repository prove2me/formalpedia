-- Prove2me | Theorems.hex_f3.hex_08.Thm_Immanant2QuotientRG_evalPoly_scale
-- name    : Immanant2QuotientRG.evalPoly_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:06:09.196261+00:00
-- url     : https://prove2.me/theorems/f308199c-a9ae-51a2-9006-a268d740cdce
-- title:
--   Eval Poly scale: Theorem 1 (POLYNOMIAL SCALING SOUNDNESS): evalPoly (polyScale k p) x = k * evalPoly p x
-- statement:
--   Theorem 1 (POLYNOMIAL SCALING SOUNDNESS): evalPoly (polyScale k p) x = k * evalPoly p x.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.evalPoly_scale` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L102-L111

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_scale (k : Int) (p : List Int) (x : Int) :
    evalPoly (polyScale k p) x = k * evalPoly p x := by sorry
