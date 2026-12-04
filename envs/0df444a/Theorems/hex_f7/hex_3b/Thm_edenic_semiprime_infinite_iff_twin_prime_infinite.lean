-- Prove2me | Theorems.hex_f7.hex_3b.Thm_edenic_semiprime_infinite_iff_twin_prime_infinite
-- name    : edenic_semiprime_infinite_iff_twin_prime_infinite
-- status  : Proved
-- author  : @mwm
-- created : 2026-12-04T03:02:05.378244+00:00
-- url     : https://prove2.me/theorems/f73b2666-f73b-5de9-b5d1-8dc3143745b5
-- title:
--   Edenic semiprime infinitude $\iff$ twin prime infinitude
-- statement:
--   An **Edenic semiprime** is a natural number that factors as the product $p(p+2)$ of a twin prime pair — two primes differing by $2$. Formally, $\mathrm{IsEdenicSemiprime}(n)$ asserts the existence of a prime $p$ such that $p+2$ is also prime and $n = p(p+2)$. The smallest examples are $15 = 3 \cdot 5$ and $35 = 5 \cdot 7$; the pair $(3,5)$ and the pair $(5,7)$ share the hinge prime $5$, the only prime belonging to two twin pairs.
--
--   This milestone states that the Edenic semiprime family is infinite if and only if the twin primes are:
--
--   $$
--   \{\, n \in \mathbb{N} \mid \mathrm{IsEdenicSemiprime}(n) \,\}\ \text{is infinite}
--   \quad\Longleftrightarrow\quad
--   \{\, p \in \mathbb{N} \mid p\ \text{is prime} \wedge\ p+2\ \text{is prime} \,\}
--   \ \text{is infinite}.
--   $$
--
--   Both directions of the biconditional belong to the statement; either implication on its own says nothing about the other set.
--
--   The equivalence is what makes the two infinitude questions interchangeable: an advance on twin primes transports onto the Edenic family and back, so the infinitude of the Edenic family and the twin prime conjecture have equal difficulty. It completes the theory of Edenic semiprimes developed on this platform, whose existing lemmas are all conditional statements whose subject class could a priori be finite; infinitude upgrades them to statements about infinitely many integers.
--
--   **Formalization Note** The correspondence between the two sets is definitional unpacking of `IsEdenicSemiprime`, so the statement needs no encoding, no choice and no arithmetic beyond multiplication.
-- source:
--   Mission "Edenic semiprime" — proposal_description.md, section "Formalization targets", Milestone 1; the underlying conjecture is Landau's fourth problem (twin prime conjecture), https://en.wikipedia.org/wiki/Twin_prime_conjecture

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime

theorem edenic_semiprime_infinite_iff_twin_prime_infinite :
    {n : ℕ | IsEdenicSemiprime n}.Infinite ↔
      {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  sorry
