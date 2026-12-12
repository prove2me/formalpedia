-- Prove2me | Theorems.hex_f8.hex_5d.Thm_OV99_evalPoly_scalePoly
-- name    : OV99.evalPoly_scalePoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:53:35.364201+00:00
-- url     : https://prove2.me/theorems/f85df3d5-e26f-5165-bc99-a09b1562f4d8
-- title:
--   Eval Poly scale Poly (ARR-2026-7RC2XVPZS898Y83V)
-- statement:
--   Formalized theorem `OV99.evalPoly_scalePoly` from **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L198-L210

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.evalPoly_scalePoly (env : Nat → Int) (c : Int) (m : Mono) (p : Poly) :
    evalPoly env (scalePoly c m p) = (c * evalMono env m) * evalPoly env p := by sorry
