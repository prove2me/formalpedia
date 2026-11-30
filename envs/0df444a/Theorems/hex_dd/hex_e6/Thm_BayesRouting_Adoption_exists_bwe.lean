-- Prove2me | Theorems.hex_dd.hex_e6.Thm_BayesRouting_Adoption_exists_bwe
-- name    : BayesRouting.Adoption.exists_bwe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:56.835312+00:00
-- url     : https://prove2.me/theorems/dde6f8e0-0da8-5232-a60b-1ade25724cd4
-- title:
--   Existence of a Bayesian Wardrop equilibrium for every $\lambda\in\Delta$
-- statement:
--   Existence of a Bayesian Wardrop equilibrium.
--
--   Let $\Gamma(\lambda)$ be a Bayesian routing game with finitely many populations $\mathcal I$, finite nonempty type spaces $\mathcal T^i$, finitely many states, edges and routes (at least one route), a common prior with full support on type profiles, total demand $D>0$, and edge costs $c^s_e$ that are positive on nonnegative loads, strictly increasing and differentiable. For every size vector $\lambda$ in the simplex $\Delta=\{\lambda\in\mathbb R^{\mathcal I}:\lambda^i\ge0,\ \sum_i\lambda^i=1\}$ there is a strategy profile $q\in\mathcal Q(\lambda)$, i.e.
--   $$q^i_r(t^i)\ge0,\qquad \sum_{r\in\mathcal R}q^i_r(t^i)=\lambda^iD\quad\text{for all } i,\ t^i,$$
--   that is a Bayesian Wardrop equilibrium: whenever $q^i_r(t^i)>0$, route $r$ minimizes the expected cost $\mathbb E[c_{r'}(q)\mid t^i]$ over all routes $r'$.
--
--   The paper notes that existence follows directly from Theorem 1: the weighted potential $\Phi$ is continuous and $\mathcal Q(\lambda)$ is a nonempty compact polytope, so $\Phi$ attains its minimum there, and every minimizer is a BWE. Existence makes the statements "for every BWE of $\Gamma(\lambda)$" in Theorem 4, Lemma 5 and Proposition 5 non-vacuous.
--
--   **Formalization Note** The game structure and `IsBWE` are those of `Definitions.Def_BayesRouting_Adoption_Game`; the simplex is Mathlib's `stdSimplex ℝ I`.
-- source:
--   M. Wu, S. Amin, A. E. Ozdaglar, Value of Information in Bayesian Routing Games, Operations Research 69(1):148-163, 2021, https://doi.org/10.1287/opre.2020.1999 (arXiv:1808.10590), Section 3.3, p. 154: remark after Theorem 1 ('The existence of BWE follows directly from Theorem 1').

import Mathlib
import Definitions.hex_f5.hex_5d.Def_BayesRouting_Adoption_Game

open Finset

namespace BayesRouting.Adoption

/-- Existence of a Bayesian Wardrop equilibrium (p. 154, consequence of Theorem 1): for every
size vector `λ` in the simplex, the game `Γ(λ)` has a BWE. -/
theorem exists_bwe {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] {S E R : Type} [Fintype S] [Fintype E]
    [DecidableEq E] [Fintype R] [Nonempty R]
    (G : Game I T S E R) (lam : I → ℝ) (hlam : lam ∈ stdSimplex ℝ I) :
    ∃ q, IsBWE G lam q := by sorry

end BayesRouting.Adoption
