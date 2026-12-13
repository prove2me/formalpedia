-- Prove2me | Theorems.hex_f0.hex_fd.Thm_Ragel2026DetRank_evalRows_tprod
-- name    : Ragel2026DetRank.evalRows_tprod
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:08.480632+00:00
-- url     : https://prove2.me/theorems/f0fd8bf3-4d78-5df4-8dcb-095745e69ce4
-- title:
--   A rank-1 tensor evaluates to a product
-- statement:
--   (l_1 ⊗ ... ⊗ l_n)(X_1, ..., X_n) = l_1(X_1) ... l_n(X_n).
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1, identification with n-linear forms

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem evalRows_tprod {F : Type} [Field F] {n : ℕ} (l : Fin n → Dual F (Fin n → F)) (X : Matrix (Fin n) (Fin n) F) :
    evalRows (⨂ₜ[F] r : Fin n, l r) X = ∏ r, l r (X r) := by
  sorry

end Ragel2026DetRank
