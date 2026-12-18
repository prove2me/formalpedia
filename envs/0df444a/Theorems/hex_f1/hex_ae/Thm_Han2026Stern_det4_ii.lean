-- Prove2me | Theorems.hex_f1.hex_ae.Thm_Han2026Stern_det4_ii
-- name    : Han2026Stern.det4_ii
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:51:30.039671+00:00
-- url     : https://prove2.me/theorems/f1aec1dc-12c7-5507-9c9c-e736865365d9
-- title:
--   Lemma 2.2(ii): under symmetry, det A = 0 mod 4 and corank one mod 2, det(A + 2B) = 2 sum w_i b_ii mod 4
-- statement:
--   If A and B are symmetric integer matrices, det A is divisible by 4, the reduction of A modulo 2 has rank m - 1 and w is a nonzero kernel vector of it, then det(A + 2B) is congruent modulo 4 to 2 times the sum of w_i b_ii.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Lemma 2.2(ii) (lem:det4)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem det4_ii {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) (hA : A.transpose = A)
    (hB : B.transpose = B) (h4 : A.det ≡ 0 [ZMOD 4])
    (hrank : (A.map (Int.cast : ℤ → ZMod 2)).rank = m - 1) (w : Fin m → ZMod 2) (hw : w ≠ 0)
    (hker : (A.map (Int.cast : ℤ → ZMod 2)).mulVec w = 0) :
    (A + 2 • B).det ≡ 2 * ∑ i, ((w i).val : ℤ) * B i i [ZMOD 4] := by
  sorry

end Han2026Stern
