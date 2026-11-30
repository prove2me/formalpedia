-- Prove2me | Theorems.hex_e5.hex_0c.Thm_ChenCapacityTerminals_Exact_Batch_recursion_step_one_oracle_call
-- name    : ChenCapacityTerminals.Exact.Batch.recursion_step_one_oracle_call
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:54:37.471131+00:00
-- url     : https://prove2.me/theorems/e50cdba8-366c-4c1b-9b72-de5cf9c9c12f
-- title:
--   Theorem 3.2 recursion step: certify $J\setminus B$, and oracle queries in the restriction to $B$ are exact
-- statement:
--   This is one step of the recursion in the proof of Theorem 3.2 of the source (Conditioned terminal batching [Qua26]), with every flow call made by a lawful exact oracle: "compute its minimizing region $B_i$ in the current graph by Lemma 3.1. Mark $J_i\setminus B_i$ as certified. If $J_i\cap B_i$ is nonempty, recurse with that list on the restriction to $B_i$. By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in $D$." The restriction is built as described there: "scan its parent once, retain arcs with heads in the child, and redirect external tails to its root."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$ with root $r\in V$, let $J\subseteq V\setminus\{r\}$, let $U>0$, and let $z\notin V$. Let $B$ be the region found by one oracle call on the supersink network of Lemma 3.1: the shore of $(G+\{t\to z\},r,z)$ without $z$. Let $R$ be the restriction to $B$, with vertex set $B\cup\{r\}$, the arcs of $G$ with head in $B$, and tails outside $B$ redirected to $r$. Then:
--   1. every $t\in J\setminus B$ is certified: every $r$-$t$ cut of $G$ has value at least $U$;
--   2. for every $t\in J\cap B$, every minimum $r$-$t$ sink side of $R$ is a minimum $r$-$t$ sink side of $G$;
--   3. for every $t\in J\cap B$, the query $(R,r,t)$ is valid, and the shore returned by $O$ on it is a minimum $r$-$t$ sink side of $G$.
--
--   So the recursive call on the region reports the original pair value of each surviving terminal.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork G J U z`, and optimality is `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Theorem 3.2: 'Mark J_i \ B_i as certified. If J_i ∩ B_i is nonempty, recurse with that list on the restriction to B_i. By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in D'; 'retain arcs with heads in the child, and redirect external tails to its root.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem recursion_step_one_oracle_call (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {r}) (U : ℝ) (hU : 0 < U)
    (z : ℕ) (hz : z ∉ G.vertices) :
    -- the region B found by one oracle call (Lemma 3.1) ...
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U z, r, z⟩).shore.erase z
    -- ... and the restriction to B: arcs with head in B, other tails redirected to the root
    let R : Network := ⟨insert r B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    -- terminals outside B are certified to have value at least U ...
    (∀ t ∈ J \ B, ∀ X, PairSide G r t X → U ≤ cut G X) ∧
    -- ... every minimum r-t side of the restriction is one of G, for t ∈ J ∩ B ...
    (∀ t ∈ J ∩ B, ∀ Y, OptimalPair R r t Y → OptimalPair G r t Y) ∧
    -- ... so the recursive oracle query (R, r, t) is valid and answers the original pair exactly
    (∀ t ∈ J ∩ B, (⟨R, r, t⟩ : ExactQuery).Valid ∧ OptimalPair G r t (O ⟨R, r, t⟩).shore) := by sorry

end ChenCapacityTerminals.Exact.Batch
