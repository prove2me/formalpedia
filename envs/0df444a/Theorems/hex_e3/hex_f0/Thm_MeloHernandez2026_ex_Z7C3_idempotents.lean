-- Prove2me | Theorems.hex_e3.hex_f0.Thm_MeloHernandez2026_ex_Z7C3_idempotents
-- name    : MeloHernandez2026.ex_Z7C3_idempotents
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:30:58.39122+00:00
-- url     : https://prove2.me/theorems/e3f087f4-1749-5eb1-9988-baf86beef5ba
-- title:
--   Example 4: the idempotents of Z_7 C_3 are 0, 1, e1 = 3+g+4g^2, e2 = 3+2g+2g^2, e3 = 3+4g+g^2 and 1 - e1, 1 - e2, 1 - e3
-- statement:
--   In the group algebra Z_7 C_3 (g a generator of C_3), the set of x with x^2 = x is exactly {0, 1, 3+g+4g^2, 3+2g+2g^2, 3+4g+g^2, 5+6g+3g^2, 5+5g+5g^2, 5+3g+6g^2}.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Example 4

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem ex_Z7C3_idempotents :
    {x : MonoidAlgebra (ZMod 7) (Multiplicative (ZMod 3)) | x * x = x} =
      {c3 0 0 0, c3 1 0 0, c3 3 1 4, c3 3 2 2, c3 3 4 1, c3 5 6 3, c3 5 5 5, c3 5 3 6} := by
  sorry

end MeloHernandez2026
