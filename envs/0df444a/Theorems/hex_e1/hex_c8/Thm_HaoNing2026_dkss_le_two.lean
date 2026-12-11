-- Prove2me | Theorems.hex_e1.hex_c8.Thm_HaoNing2026_dkss_le_two
-- name    : HaoNing2026.dkss_le_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:55:37.656033+00:00
-- url     : https://prove2.me/theorems/e1c8ca3d-8e4d-5d74-a0b7-6075b2c146f0
-- title:
--   The conjecture for $k\le2$
-- statement:
--   Let $Z$ be a finite abelian group with $|Z|>1$, $k\le2$ and $k<p(Z)$. For distinct $a_1,\dots,a_k$ and any $b_1,\dots,b_k$ some permutation makes the sums $a_i+b_{\sigma(i)}$ pairwise distinct.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), special case of Theorem 1.2

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem dkss_le_two {Z : Type*} [AddCommGroup Z] [Fintype Z] [Nontrivial Z] (k : ℕ)
    (hk2 : k ≤ 2) (hk : k < leastPrimeDivisor Z) (a : Fin k → Z) (ha : Function.Injective a)
    (b : Fin k → Z) : HasDistinctSums a b := by sorry

end HaoNing2026
