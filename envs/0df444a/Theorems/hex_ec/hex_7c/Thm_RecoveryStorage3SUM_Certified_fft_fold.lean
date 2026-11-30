-- Prove2me | Theorems.hex_ec.hex_7c.Thm_RecoveryStorage3SUM_Certified_fft_fold
-- name    : RecoveryStorage3SUM.Certified.fft_fold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:10.50741+00:00
-- url     : https://prove2.me/theorems/ec7cdae0-39ec-525c-98bc-b7e36739fcb8
-- title:
--   Section 5.3: folding a polynomial product gives the cyclic convolution
-- statement:
--   Cyclic convolution from a polynomial product, Section 5.3 (computing the check), p.15.
--
--   Let $p\ge1$, let $S_0,\dots,S_{p-1}$ and $T_0,\dots,T_{p-1}$ be integers, and consider the polynomials
--
--   $$f(x)=\sum_{u=0}^{p-1}S_u x^u,\qquad g(x)=\sum_{v=0}^{p-1}T_v x^v$$
--
--   of degree less than $p$. For every $r\in[p]$, the coefficient of $x^r$ plus the coefficient of $x^{r+p}$ in the product $fg$ equals the cyclic convolution of $S$ and $T$ at $r$:
--
--   $$[x^r](fg)+[x^{r+p}](fg)=\sum_{u\in[p]}S_u\,T_{(r-u)\bmod p}.$$
--
--   This is how the six cyclic convolutions $\sum_u S_i[u]\,T_j[(r-u)\bmod p]$ defining $U_0,U_1,U_2$ are computed for all $r\in[p]$ at once: one FFT polynomial multiplication in $O(p\log p)$ time, followed by folding the coefficients of degree $\ge p$.
--
--   **Formalization Note** $(r-u)\bmod p$ is written $(r+p-u)\bmod p$ in natural-number arithmetic; the polynomials are Mathlib polynomials over $\mathbb Z$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, computing the check (FFT and folding the coefficient of x^{r+p}), p.15

import Mathlib

namespace RecoveryStorage3SUM.Certified

open Polynomial

/-- Section 5.3, p.15: if `S, T` are coefficient vectors of polynomials of degree `< p`, then adding
the coefficient of `x^{r+p}` to the coefficient of `x^r` in their product gives the cyclic
convolution `∑_{u ∈ [p]} S[u] T[(r - u) mod p]`, for every `r ∈ [p]`. -/
theorem fft_fold (p r : ℕ) (hr : r < p) (S T : ℕ → ℤ) :
    ((∑ u ∈ Finset.range p, C (S u) * X ^ u) * (∑ v ∈ Finset.range p, C (T v) * X ^ v)).coeff r +
      ((∑ u ∈ Finset.range p, C (S u) * X ^ u) *
        (∑ v ∈ Finset.range p, C (T v) * X ^ v)).coeff (r + p) =
      ∑ u ∈ Finset.range p, S u * T ((r + p - u) % p) := by sorry

end RecoveryStorage3SUM.Certified
