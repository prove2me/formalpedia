-- Prove2me | Theorems.hex_e5.hex_91.Thm_ChenCapacityTerminals_Exact_Cor42_all_terminal_batch_selects_optimum
-- name    : ChenCapacityTerminals.Exact.Cor42.all_terminal_batch_selects_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:15.212571+00:00
-- url     : https://prove2.me/theorems/e5916415-18ce-418a-9f95-4cc568ac689b
-- title:
--   Corollary 4.2: with all nonroots as terminals, a cheapest leaf cut below $U$ is a rooted optimum
-- statement:
--   This is the selection rule in the proof of Corollary 4.2 of the source, for one Lemma 3.1 region, with every flow call made by a lawful exact oracle: "On success, use Theorem 3.2 with all nonroot vertices as the terminal list. If it reports any value below $U$, its cheapest reported cut is globally optimal for the rooted problem: it is the least over all terminals below $U$ and every other terminal value is at least $U$."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$ with root $r\in V$, and let $U>0$. Take all nonroots $J=V\setminus\{r\}$ as terminals, and let:
--   1. $B$ be the region returned by one oracle call on the supersink network of Lemma 3.1, with fresh supersink $\operatorname{dummy}(G)$;
--   2. $R$ be the restriction of $G$ to $B$;
--   3. $X_t$ be the shore returned by $O$ on the leaf query $(R,r,t)$, for $t\in J\cap B$.
--
--   If $t\in J\cap B$ has the cheapest leaf shore and $f(X_t)<U$, then $X_t$ is a rooted minimum sink side of $G$:
--   $$
--   f(X_t)=\lambda=\min_{\emptyset\ne Y\subseteq V\setminus\{r\}}f(Y).
--   $$
--
--   **Formalization Note.** The supersink network is `enclosureNetwork`, the fresh label is `dummy G`, and optimality is `OptimalRoot`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Corollary 4.2: 'use Theorem 3.2 with all nonroot vertices as the terminal list. If it reports any value below U, its cheapest reported cut is globally optimal for the rooted problem.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cor42

theorem all_terminal_batch_selects_optimum (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (U : ℝ) (hU : 0 < U) :
    -- all nonroot vertices form the terminal list
    let J : Finset ℕ := G.vertices \ {r}
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U (dummy G), r, dummy G⟩).shore.erase (dummy G)
    let R : Network := ⟨insert r B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    let X : ℕ → Finset ℕ := fun t => (O ⟨R, r, t⟩).shore
    -- if the cheapest reported leaf cut is below U, it is a rooted minimum cut of G
    ∀ t ∈ J ∩ B, (∀ s ∈ J ∩ B, cut G (X t) ≤ cut G (X s)) → cut G (X t) < U →
      OptimalRoot G r (X t) := by sorry

end ChenCapacityTerminals.Exact.Cor42
