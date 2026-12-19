-- Prove2me | Theorems.hex_fd.hex_af.Thm_PrimeGaps_chen_growing
-- name    : PrimeGaps.chen_growing
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:42.723984+00:00
-- url     : https://prove2.me/theorems/fdafc71a-a00c-54a5-9bd6-9ae103d5b7f8
-- title:
--   Two-sided isolation of Chen primes for growing margins
-- statement:
--   Let $C(x,M)$ count primes $p\le x$ for which $p+2$ has at most two prime factors counted with multiplicity and the $M$ integers immediately before $p$ and after $p+2$ are all composite. Assume the arithmetic-progression estimate from Lewulis: for each $A>0$, uniformly for $1\le Q\le(\log x)^A$, the number of Chen primes $p\le x$ with $Q\mid p+1$ is bounded below by a positive constant times $x/(Q\log^2 x)$ for all sufficiently large $x$. Assume also the upper asymptotic estimate for the primorial, $\log\prod_{\ell\le y,\ \ell\ {\rm prime}}\ell\le(1+o(1))y$. For each $c,\varepsilon>0$, some $K>0$ satisfies $C(x,\lfloor c\log\log x\rfloor)\ge Kx/(\log x)^{2+c+\varepsilon}$ for all sufficiently large natural $x$.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=5 — Adnan Ahmad, Proposition 8, growing margin

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.chen_growing : PrimeGaps.LewulisAP →
  PrimeGaps.PrimorialPNT → ∀ {c ε : ℝ}, 0 < c → 0 < ε → PrimeGaps.ChenLower (PrimeGaps.margin c) (2 + c + ε) := by sorry
