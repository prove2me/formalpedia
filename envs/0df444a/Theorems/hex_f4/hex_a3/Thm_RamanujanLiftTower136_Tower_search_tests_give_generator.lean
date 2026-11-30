-- Prove2me | Theorems.hex_f4.hex_a3.Thm_RamanujanLiftTower136_Tower_search_tests_give_generator
-- name    : RamanujanLiftTower136.Tower.search_tests_give_generator
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:43.063256+00:00
-- url     : https://prove2.me/theorems/f4a3ec7f-d7a9-539d-9397-9001a54e98a8
-- title:
--   Lemma 7.1: $\pi\in P$ and $|N(\pi)|=p$ imply $(\pi)=P$
-- statement:
--   This formalizes the final step in the proof of Lemma 7.1: "containment in $P$ and equality of norms imply $(\pi)=P$". It shows that the arithmetic tests of the search (7.2) detect exactly the generators of $P$.
--
--   **Setting.** Let $p\equiv1\pmod{17}$ be prime, let $s_p$ be the smaller root of $X^2-X-4$ modulo $p$, and let $P=(p,\omega-s_p)\subseteq\mathcal O_F$. Write $N=N_{F/\mathbb Q}$.
--
--   **Statement.**
--
--   1. If $\pi\in P$ and $|N(\pi)|=p$, then $(\pi)=P$.
--
--   2. In coordinates: let $\pi=a+b\omega$ with $a,b\in\mathbb Z$. If
--   $$a^2+ab-4b^2=p\qquad\text{and}\qquad a+bs_p\equiv0\pmod p,$$
--   then $(\pi)=P$.
--
--   3. Conversely, every generator $\pi$ of $P$ lies in $P$ and has $|N(\pi)|=p$.
--
--   The norm test and the congruence in (7.2) are therefore exactly the conditions for a generator. The remaining sign and trace tests in (7.2) select a totally positive, balanced one.
--
--   **Formalization Note** `QuadraticAlgebra.norm` is the field norm; `admissible`, `smallerRoot` and `P` are the platform definitions.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.1, proof of Lemma 7.1: tests (7.2) 'a^2 + ab − 4b^2 = p, 2a + b > 0, (2a + b)^2 ≤ 68p, a + b s_p ≡ 0 (mod p)' and 'Finally, containment in P and equality of norms imply (π) = P.'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem search_tests_give_generator :
    ∀ p : ℕ, admissible p →
      (∀ z : OF, z ∈ P p → |QuadraticAlgebra.norm (z : F)| = p → Ideal.span {z} = P p) ∧
      (∀ (z : OF) (a b : ℤ), (z : F) = a + b * omega → a ^ 2 + a * b - 4 * b ^ 2 = p →
        (a + b * (smallerRoot p : ℤ)) % (p : ℤ) = 0 → Ideal.span {z} = P p) ∧
      (∀ z : OF, Ideal.span {z} = P p → z ∈ P p ∧ |QuadraticAlgebra.norm (z : F)| = p) := by sorry
end RamanujanLiftTower136.Tower
