-- Prove2me | Theorems.hex_e1.hex_14.Thm_TrulySubcubicAPSP_CorollaryD_apsp
-- name    : TrulySubcubicAPSP.CorollaryD_apsp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T07:29:59.157057+00:00
-- url     : https://prove2.me/theorems/e114e7ce-22b8-5200-b77c-26250952d4e2
-- title:
--   Corollary D — APSP in n^{2.99388+o(1)}
-- statement:
--   For every positive rational delta there is a uniform word-RAM program solving exact APSP on directed $n$-vertex graphs with integer weights of absolute value at most $n^\kappa$ and no negative-weight closed walk within $O(n^{2.99388+\delta})$ steps. This is the fixed-delta rendering of Corollary D ($n^{3-\varepsilon\gamma+o(1)}$ at $\varepsilon\gamma=0.00612$); at delta = 0.00001 it implies the mission goal O(n^2.99389).
-- source:
--   https://github.com/Majdoddin/formal-math/blob/56c598548d70c7eed7d0e9082d148114cab50966/papers/thin-matrix-products-v2/main.tex, Corollary D (Corollary x:cor:fg(e)), Corollary e:cor:C

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.CorollaryD_apsp :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.APSP.SolvedInTime (2.99388 + δ) := by
  sorry
