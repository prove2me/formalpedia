-- Prove2me | Theorems.hex_eb.hex_ab.Thm_RomanivSagan2026_strict_sep_poly
-- name    : RomanivSagan2026.strict_sep_poly
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:51:27.262104+00:00
-- url     : https://prove2.me/theorems/ebabcc0d-c726-5408-9d35-9f790f7f09ab
-- title:
--   Theorem 6, case 2: the separation over k[x]
-- statement:
--   For every field $k$, $\left(\begin{smallmatrix}x+1&1\\0&1\end{smallmatrix}\right)\in\mathrm{SClear}_{ur}(M_2(k[x]))\setminus\mathrm{SClear}_{sr}(M_2(k[x]))$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 5, Theorem 6 (case 2)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem strict_sep_poly {k : Type*} [Field k] :
    IsSClearUR !![(Polynomial.X : Polynomial k) + 1, 1; 0, 1] ∧
    ¬ IsSClearSR !![(Polynomial.X : Polynomial k) + 1, 1; 0, 1] := by sorry

end RomanivSagan2026
