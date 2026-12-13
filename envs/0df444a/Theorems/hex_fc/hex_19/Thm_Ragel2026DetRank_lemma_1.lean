-- Prove2me | Theorems.hex_fc.hex_19.Thm_Ragel2026DetRank_lemma_1
-- name    : Ragel2026DetRank.lemma_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:17.848888+00:00
-- url     : https://prove2.me/theorems/fc192670-3d29-54c6-a319-fcf4bf6a3984
-- title:
--   Lemma 1: exact character sum on GL_n(F_2)
-- statement:
--   If U has rank d over F_2, then (1/|GL_n(F_2)|) sum over X in GL_n(F_2) of (-1)^{tr(U X^T)} = (-1)^d / prod_{j<d} (2^{n-j} - 1).
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Lemma 1, Eq. (2)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem lemma_1 {n : ℕ} (U : Matrix (Fin n) (Fin n) (ZMod 2)) :
    charSum U = (-1) ^ U.rank / D n U.rank := by
  sorry

end Ragel2026DetRank
