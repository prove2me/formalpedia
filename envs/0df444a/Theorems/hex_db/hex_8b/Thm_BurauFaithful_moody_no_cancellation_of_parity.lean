-- Prove2me | Theorems.hex_db.hex_8b.Thm_BurauFaithful_moody_no_cancellation_of_parity
-- name    : BurauFaithful.moody_no_cancellation_of_parity
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:05:36.243467+00:00
-- url     : https://prove2.me/theorems/db8b932c-c525-5703-8d67-b1e8aef1cecc
-- title:
--   Parity condition implies no cancellation (combinatorial core of Lemma 4.2)
-- statement:
--   Let $(\epsilon_1,k_1),\dots,(\epsilon_m,k_m)$, with $m\ge1$, be a sequence of signs $\epsilon_i\in\{\pm1\}$ and exponents $k_i\in\mathbb Z$. Suppose consecutive terms satisfy the parity rule
--   $$\epsilon_{i+1}=(-1)^{\,k_{i+1}-k_i}\,\epsilon_i\qquad(1\le i<m).$$
--   Then the signed sum $\sum_{i=1}^m\epsilon_i t^{k_i}$ admits **no cancellations**: whenever $k_i=k_j$ we have $\epsilon_i=\epsilon_j$. In particular
--   $$\sum_{i=1}^m\epsilon_i\,t^{k_i}\neq0\quad\text{in }\mathbb Z[t,t^{-1}].$$
--
--   This is the combinatorial core of Lemma 4.2 of the source. There, $\epsilon_i t^{k_i}$ are the Moody monomials attached to the intersection points $q_i$ of the arcs $\alpha$ and $\beta$. By Lemma 3.1 the total winding number of the $i$-th disk is $W_i=k_{i+1}-k_i$, and $|W_i|$ counts its punctures, so the parity condition (a disk is sign-changing iff it contains an odd number of punctures) is exactly the displayed rule. The proof is the source's: $\epsilon_i(-1)^{k_i}$ is constant along the sequence.
-- source:
--   Bharathram–Birman–Brendle, The Burau representation of B4 is faithful, arXiv:2607.05283v2, Section 4, Lemma 4.2 (p. 8) and the parity condition (p. 7), using Lemma 3.1 and Corollary 3.2 (p. 6).

import Mathlib
open LaurentPolynomial

namespace BurauFaithful

theorem moody_no_cancellation_of_parity (L : List (ℤ × ℤ)) (hne : L ≠ [])
    (hsign : ∀ p ∈ L, p.1 = 1 ∨ p.1 = -1)
    (hpar : L.IsChain fun p q => q.1 = (-1) ^ (q.2 - p.2).natAbs * p.1) :
    (∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1) ∧
      (L.map fun p => (C p.1 * T p.2 : LaurentPolynomial ℤ)).sum ≠ 0 := by sorry

end BurauFaithful
