-- Prove2me | Theorems.hex_ef.hex_51.Thm_Gabric2026_lem_substitutions
-- name    : Gabric2026.lem_substitutions
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:28:21.116889+00:00
-- url     : https://prove2.me/theorems/ef51be36-4355-5a3d-b1b1-2a020f5cc794
-- title:
--   Lemma 2: L(x)0 and 1H(x) are rich when x is rich
-- statement:
--   If x is a binary rich word, then L(x)0 and 1H(x) are rich.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 2

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lem_substitutions (x : List (Fin 2)) (hx : IsRich x) :
    IsRich (subL x ++ [0]) ∧ IsRich (1 :: subH x) := by
  sorry

end Gabric2026
