-- Prove2me | Theorems.hex_f7.hex_24.Thm_ChenCapacityTerminals_Exact_Cor42_budget_test_succeeds_network
-- name    : ChenCapacityTerminals.Exact.Cor42.budget_test_succeeds_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:23:24.389667+00:00
-- url     : https://prove2.me/theorems/f724d5b5-4118-5e5c-a645-4aeffdc2065b
-- title:
--   Corollary 4.2: with $U\le2\lambda$ and $p\ge2R$ the graph is conditioned at $U/p$ and the one-flow test succeeds
-- statement:
--   This is the success of the one-flow test in the proof of Corollary 4.2: "At each budget and each of the dyadic scales from Section 4, ask the one-flow test whether the uncontracted graph is conditioned at rate $U/p$, where $U=2L$. ... At a scale with $L\le\lambda<U$ we have $U\le2\lambda$. The test therefore succeeds as soon as $p\ge2R$, since $f(X)\ge\lambda b(X)/R$ for all $X$."
--
--   Let $G$ be a valid loopless directed network on $V$ with root $r\in V$ and masses $b$. Let $\lambda>0$ be a lower bound for every rooted cut. Let $R\ge1$ satisfy $\lambda\,b(X)\le R\,f(X)$ for every nonempty rooted side $X$, which holds for
--   $$R=\max_{\emptyset\ne X\subseteq V\setminus\{r\}}\frac{\lambda\,b(X)}{f(X)} .$$
--   If $0\le U\le2\lambda$ and $p\ge2R$, then:
--   1. the uncontracted graph is conditioned at rate $U/p$: $\frac Up\,b(X)\le f(X)$ for every $X\subseteq V\setminus\{r\}$;
--   2. the one-flow test succeeds: some flow $0\le g\le c$ from the root delivers exactly $\frac Up\,b(v)$ to every nonroot $v$.
--
--   **Formalization Note.** Conditioning is the mission predicate `Conditioned`, rooted sides are `RootSide`, $b(X)$ is `mass b X`, and flows on ordered pairs are bounded by `weight`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.2, Corollary 4.2 and its proof: 'The test therefore succeeds as soon as p >= 2R, since f(X) >= lambda b(X)/R for all X.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cor42

theorem budget_test_succeeds_network (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (b : ℕ → ℕ) (lam R U p : ℝ) (hlam : 0 < lam)
    -- lam is a lower bound for every rooted cut, and R bounds the ratio lam b(X) / f(X)
    (hlow : ∀ X, RootSide G r X → lam ≤ cut G X)
    (hR : ∀ X, RootSide G r X → lam * (mass b X : ℝ) ≤ R * cut G X) (hR1 : 1 ≤ R)
    -- the scale and budget: U ≤ 2 lam and p ≥ 2R
    (hU : 0 ≤ U) (hUl : U ≤ 2 * lam) (hp : 2 * R ≤ p) :
    -- the uncontracted graph is conditioned at rate U / p ...
    Conditioned G r b (U / p) ∧
    -- ... so the one-flow test of Corollary 4.2 succeeds
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      ∀ v ∈ G.vertices \ {r},
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = U / p * b v := by sorry

end ChenCapacityTerminals.Exact.Cor42
