-- Prove2me | Theorems.hex_de.hex_10.Thm_HuoTam2026_d4_identity
-- name    : HuoTam2026.d4_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T17:16:22.67973+00:00
-- url     : https://prove2.me/theorems/de107097-ade5-5fc4-8456-c0cf7687cd36
-- title:
--   Lemma 3.4: d_4(X) = (1/2)||X*X - XX*||_F^2 + 2||Im X^2||_F^2
-- statement:
--   For every complex square X, tr|X|^4 - Re tr X^4 = (1/2)||X*X - XX*||_F^2 + 2||Im(X^2)||_F^2.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Lemma 3.4

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem d4_identity {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    dEll 4 X = 1 / 2 * frobSq (Xᴴ * X - X * Xᴴ) + 2 * frobSq (imPart (X ^ 2)) := by
  sorry

end HuoTam2026
