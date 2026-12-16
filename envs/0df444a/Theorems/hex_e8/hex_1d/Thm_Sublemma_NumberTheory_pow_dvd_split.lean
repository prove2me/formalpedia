-- Prove2me | Theorems.hex_e8.hex_1d.Thm_Sublemma_NumberTheory_pow_dvd_split
-- name    : Sublemma.NumberTheory.pow_dvd_split
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T15:48:39.612782+00:00
-- url     : https://prove2.me/theorems/e81d8197-a825-52b8-b205-5298d2d62379
-- title:
--   Prime power dividing n(n+1) divides n or n+1
-- statement:
--   If a prime power $p^e$ divides $n(n + 1)$, then $p^e \mid n$ or $p^e \mid n + 1$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/NumberTheory/Arithmetic.lean

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Int.Basic

namespace Sublemma.NumberTheory
lemma pow_dvd_split {p e n : ℕ} (hp : p.Prime) (h : p ^ e ∣ n * (n + 1)) :
    p ^ e ∣ n ∨ p ^ e ∣ n + 1 := by sorry
end Sublemma.NumberTheory
