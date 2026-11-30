-- Prove2me | Theorems.hex_f0.hex_2c.Thm_MarkovMixing_exists_pow_pos
-- name    : MarkovMixing.exists_pow_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-08-21T01:41:51.989387+00:00
-- url     : https://prove2.me/theorems/f02cd7a5-7d4c-454d-8bfd-ea23ed0bea71
-- title:
--   Proposition 1.7 -- a positive power of an irreducible aperiodic chain
-- statement:
--   If the stochastic matrix $P$ is irreducible and aperiodic, then there is an integer $r>0$ such that every entry of $P^r$ is strictly positive: $P^r(x,y)>0$ for all states $x,y$. This is the number-theoretic heart of the Convergence Theorem.
-- source:
--   D. A. Levin, Y. Peres, E. L. Wilmer, Markov Chains and Mixing Times, AMS 2009, https://documents.epfl.ch/groups/i/ip/ipg/www/2013-2014/Random_Walks/markovmixing.pdf, Section 1.3, Proposition 1.7, p. 8

import Definitions.hex_4f.hex_b1.Def_mm_basic

namespace MarkovMixing

/-- **Proposition 1.7** (LPW): if `P` is irreducible and aperiodic, then some
power of `P` has all entries strictly positive. -/
theorem exists_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : IsStochastic P) (hirr : Irreducible P)
    (hap : Aperiodic P) :
    ∃ r : ℕ, 0 < r ∧ ∀ x y : V, 0 < (P ^ r) x y := by
  sorry

end MarkovMixing
