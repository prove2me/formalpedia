-- Prove2me | Theorems.hex_e6.hex_d0.Thm_SymBoolFunc_two_pow_card_roots_mul_le
-- name    : SymBoolFunc.two_pow_card_roots_mul_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:21.014329+00:00
-- url     : https://prove2.me/theorems/e6d08165-353c-52e5-beec-899df4eaac56
-- title:
--   Counting zeros: $2^k|p(z_0)|\le\max_{|z-z_0|=\rho}|p|$
-- statement:
--   Let $p\in\mathbb C[z]$, $z_0\in\mathbb C$, $\rho>0$, and $B\in\mathbb R$ with $|p(z)|\le B$ for all $z$ with $|z-z_0|=\rho$. Let $k$ be the number of zeros of $p$ in the closed disk $|z-z_0|\le\rho/2$, counted with multiplicity. Then
--   $$2^k\,|p(z_0)|\le B .$$
--
--   This is the zero-counting tool of Section 3.6 (stated for polynomials). It converts a lower bound at a point and an upper bound on a surrounding circle into a bound on the number of nearby zeros, as in the proof of the angular count (Lemma 5.7).
--
--   **Formalization Note.** For $p=0$ Lean's root multiset is empty and the inequality reads $0\le B$, which holds since the circle is nonempty; so no hypothesis $p\ne0$ is needed.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.6, Classical tools (Counting zeros). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ClassicalTools.lean#L89-L147

import Mathlib

namespace SymBoolFunc

open Polynomial Metric
open scoped ComplexConjugate

theorem two_pow_card_roots_mul_le (p : ℂ[X]) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℝ} (hB : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ B) :
    2 ^ (p.roots.filter fun a ↦ ‖a - z₀‖ ≤ ρ / 2).card * ‖p.eval z₀‖ ≤ B := by sorry

end SymBoolFunc
