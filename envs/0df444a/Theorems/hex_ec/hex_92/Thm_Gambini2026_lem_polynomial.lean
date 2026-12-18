-- Prove2me | Theorems.hex_ec.hex_92.Thm_Gambini2026_lem_polynomial
-- name    : Gambini2026.lem_polynomial
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:25:35.281456+00:00
-- url     : https://prove2.me/theorems/ec923b7f-74b7-52f6-b0d2-8560f9f87d75
-- title:
--   Lemma 2.1: the polynomial P_k near the diagonal
-- statement:
--   For k >= 1 there is a rational polynomial P of degree 2k with P(N) = s(N, N - k) for N > k, vanishing at 0, ..., k, with (2k)! P integral, lowest term -(B_k / k) X for even k and (k B_(k-1) / (2 (k - 1))) X^2 for odd k >= 3.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Lemma 2.1

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem lem_polynomial (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Polynomial ℚ, P.natDegree = 2 * k ∧
      (∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N - k)) ∧
      (∀ i : ℕ, i ≤ k → P.eval (i : ℚ) = 0) ∧
      (∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = Polynomial.C ((2 * k).factorial : ℚ) * P) ∧
      (Even k → P.coeff 0 = 0 ∧ P.coeff 1 = -bernoulli k / k) ∧
      (Odd k → 3 ≤ k → P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧
        P.coeff 2 = k * bernoulli (k - 1) / (2 * (k - 1))) := by
  sorry

end Gambini2026
