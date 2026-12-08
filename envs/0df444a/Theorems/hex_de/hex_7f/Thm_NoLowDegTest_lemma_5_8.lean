-- Prove2me | Theorems.hex_de.hex_7f.Thm_NoLowDegTest_lemma_5_8
-- name    : NoLowDegTest.lemma_5_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:10.364483+00:00
-- url     : https://prove2.me/theorems/de7fb0b4-7ce7-5ac0-aaca-db7ef65ce2fe
-- title:
--   Lemma 5.8 — $h_d(A)\le D_{d,q}(r)$ implies $|A|\le q^r$
-- statement:
--   Let $q$ be prime, $m\in\mathbb N$, $d\ge1$ and $r\in\mathbb N$. If $A\subseteq\mathbb F_q^m$ satisfies $h_d(A)\le D_{d,q}(r)$, then $|A|\le q^r$.
--
--   Differences from the source:
--   - generalization: Section 5.1 context m ≥ 1, 0 ≤ r ≤ m and d ≤ m(q−1) (the lemma itself prints only d ≥ 1) → every m, every r and every d ≥ 1; reason: for r ≥ m, |A| ≤ q^m ≤ q^r; for m = 0, |A| ≤ 1 ≤ q^r; for d > m(q−1), P_{m,d,q} is all functions, so h_d(A) = |A| and D_{d,q}(r) = q^r; the printed range is the special case
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 5.8, p. 27

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 5.8, arXiv:2608.00265v1, p. 27: let `d ≥ 1`. If `A ⊆ F_q^m` satisfies
`h_d(A) ≤ D_{d,q}(r)`, then `|A| ≤ q^r`. -/
theorem lemma_5_8 {m q : ℕ} [Fact q.Prime] (d r : ℕ) (hd : 1 ≤ d) (A : Set (Fin m → ZMod q))
    (hA : hdim m q d A ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    A.ncard ≤ q ^ r := by sorry

end NoLowDegTest
