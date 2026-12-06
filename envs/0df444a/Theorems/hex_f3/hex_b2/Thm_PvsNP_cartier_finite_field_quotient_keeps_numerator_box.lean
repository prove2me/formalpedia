-- Prove2me | Theorems.hex_f3.hex_b2.Thm_PvsNP_cartier_finite_field_quotient_keeps_numerator_box
-- name    : PvsNP.cartier_finite_field_quotient_keeps_numerator_box
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:22:52.68409+00:00
-- url     : https://prove2.me/theorems/f3b2eec1-f60d-5c68-9f87-65637c0a0a10
-- title:
--   Cartier coefficient extraction preserves a bounded rational numerator
-- statement:
--   Work over a finite field whose size is a power of its exponential characteristic. Suppose a multivariate power series is a numerator times the inverse of a denominator, with both numerator and denominator supported in a common coordinate-degree box. Select one radix residue class in each coordinate and divide the selected exponents by the radix after removing the residues. The resulting series has the same denominator. Its numerator is obtained by first multiplying the old numerator by the denominator to the radix-minus-one power, then selecting the residues, and the numerator still fits the same degree box.
-- source:
--   Cartier operator on rational series, cf. Rowland, Stipulanti, and Yassawi (arXiv:2308.10977).

import Mathlib

theorem PvsNP.cartier_finite_field_quotient_keeps_numerator_box {σ K : Type} [Field K] [Fintype K]
    (p b : ℕ) [ExpChar K p] (hp : p ≠ 0) (size : Fintype.card K = p ^ b)
    (cap : σ → ℕ) (d : σ →₀ ℕ) (bounded : ∀ i, d i < p ^ b)
    (P Q I : MvPowerSeries σ K) (inverse : Q * I = 1)
    (hP : ∀ k i, cap i < k i → MvPowerSeries.coeff k P = 0)
    (hQ : ∀ k i, cap i < k i → MvPowerSeries.coeff k Q = 0) :
    let select : MvPowerSeries σ K → MvPowerSeries σ K :=
      fun F k => MvPowerSeries.coeff ((p ^ b) • k + d) F
    select (P * I) = select (P * Q ^ (p ^ b - 1)) * I ∧
      ∀ k i, cap i < k i → MvPowerSeries.coeff k (select (P * Q ^ (p ^ b - 1))) = 0 := by sorry
