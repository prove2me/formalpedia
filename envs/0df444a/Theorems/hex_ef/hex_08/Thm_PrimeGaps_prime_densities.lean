-- Prove2me | Theorems.hex_ef.hex_08.Thm_PrimeGaps_prime_densities
-- name    : PrimeGaps.prime_densities
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:28.322568+00:00
-- url     : https://prove2.me/theorems/ef08facd-159c-553d-8ace-d7c63360931d
-- title:
--   Three explicit lower Banach density bounds
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assuming $L(50)$, the lower Banach densities of $\{m:qm\in P_-\}$ for $q=1,2,6$ are at least $1/294$, $1/147$, and $1/98$, respectively.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=1 — Adnan Ahmad, Theorem 2, numerical specializations

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.prime_densities : PrimeGaps.DHL 50 →
  1 / 294 ≤ PrimeGaps.lowerBanach (PrimeGaps.scaled PrimeGaps.PreGap 1) ∧
    1 / 147 ≤ PrimeGaps.lowerBanach (PrimeGaps.scaled PrimeGaps.PreGap 2) ∧
      1 / 98 ≤ PrimeGaps.lowerBanach (PrimeGaps.scaled PrimeGaps.PreGap 6) := by sorry
