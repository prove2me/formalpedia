-- Prove2me | Theorems.hex_ef.hex_ec.Thm_LL_EMHalf1201_LFunction_EM2_bound
-- name    : LL_EMHalf1201.LFunction_EM2_bound
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T12:39:56.918367+00:00
-- url     : https://prove2.me/theorems/efec3c91-2351-5be1-b423-5065b7a5bc08
-- title:
--   Euler-Maclaurin with two Bernoulli terms for $L(s,\chi)$ via Hurwitz zeta
-- statement:
--   For every Dirichlet character $\chi$ modulo $q$, every $s$ with $\Re s>0$, $s\ne1$, and every $N\ge0$, the difference between $L(s,\chi)$ and $q^{-s}\sum_{a=1}^{q}\chi(a)\bigl(\sum_{n<N}(n+a/q)^{-s}+\frac{(N+a/q)^{1-s}}{s-1}+\frac{(N+a/q)^{-s}}{2}+\frac{s(N+a/q)^{-s-1}}{12}\bigr)$ has absolute value at most $\frac{|s||s+1|}{12}\,q^{-\Re s}\,\frac{\sum_{a=1}^{q}|\chi(a)|(N+a/q)^{-\Re s-1}}{\Re s+1}$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. M. Edwards, Riemann's Zeta Function, Chapter 6; E. C. Titchmarsh, The Theory of the Riemann Zeta-Function, Section 2.1, display 2.1.5, shifted by $a/q$; Davenport, Multiplicative Number Theory, Chapter 9

import Mathlib

open Complex

namespace LL_EMHalf1201
variable {q : ℕ} [NeZero q] in
theorem LFunction_EM2_bound (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (N : ℕ) :
    ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by sorry
end LL_EMHalf1201
