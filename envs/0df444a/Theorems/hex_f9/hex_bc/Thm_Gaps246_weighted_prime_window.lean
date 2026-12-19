-- Prove2me | Theorems.hex_f9.hex_bc.Thm_Gaps246_weighted_prime_window
-- name    : Gaps246.weighted_prime_window
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:48:41.513647+00:00
-- url     : https://prove2.me/theorems/f9bcfbd4-18e2-5cc1-bf94-adad5ad878da
-- title:
--   Divisor weighted dyadic prime discrepancy at a level of distribution
-- statement:
--   Given level of distribution $0<\theta<1$, the sum of one plus the maximal reduced residue class prime discrepancy in $(N,2N]$, weighted by $\tau_{3k}(q)$ over $1\le q\le N^\theta$, is $O(N/(\log N)^{252})$ for each fixed $k$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Sieve/S2m/CRT and Sieve/S2m/Error. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open scoped ArithmeticFunction.zeta

theorem Gaps246.weighted_prime_window (k : ℕ) (θ : ℝ) (ht : θ ∈ Set.Ioo (0:ℝ) 1)
    (hLD : Nat.HasLevelOfDistribution Set.univ θ 1) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ N : ℕ, T ≤ (N:ℝ) →
      (∑ q ∈ Icc 1 ⌊(N:ℝ)^θ⌋₊,
        (((ζ ^ (3*k) : ArithmeticFunction ℕ) q):ℝ) *
        (fun (N q : ℕ) => (1:ℝ) + ⨆ a : (ZMod q)ˣ,
        |((#{n ∈ Ioc N (2*N) | n.Prime ∧ ((n : ℕ) : ZMod q) = a.val}) : ℝ) -
          ((#{n ∈ Ioc N (2*N) | n.Prime}) : ℝ) / q.totient|) N q) ≤ C * N / (Real.log N)^252 := by sorry
