-- Prove2me | Theorems.hex_e5.hex_84.Thm_ChenCapacityTerminals_Exact_Sched_probe_flow_hits_optimum
-- name    : ChenCapacityTerminals.Exact.Sched.probe_flow_hits_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:55:35.491878+00:00
-- url     : https://prove2.me/theorems/e58407fd-e6d3-5e93-a222-28c8c08223a1
-- title:
--   Schedule step 1: probes are $\ge\lambda$, and one probe flow at a terminal inside an optimal side returns a rooted optimum
-- statement:
--   This is the probing step of the schedule in Section 4 on the mission's networks. Step 1 reads: "Construct $P_d$ on the original graph. Probe its terminals by separate original $r$-to-terminal minimum cuts and retain the best shore." The proof of Theorem 1.1 adds: "In the initial batch a full-graph $r$-to-$t$ cut has value $\lambda$."
--
--   Let $G$ be a valid loopless directed network on $V$ with root $r\in V$, and let $T\subseteq V\setminus\{r\}$ be a set of probed terminals. Let $S$ be an optimal rooted sink side, so $\lambda=f(S)$ is the rooted minimum cut. Then:
--   1. every probe is at least $\lambda$: for $t\in T$, every $r$-to-$t$ sink side $X$ has $f(X)\ge\lambda$;
--   2. if some probed terminal $t\in T$ lies in $S$, then the single fixed-pair maximum flow from $r$ to $t$ has value $\lambda$. Its minimum-cut shore $X$ is a minimum $r$-to-$t$ side with $f(X)=\lambda$, and it is a global rooted optimum.
--
--   So retaining the best shore over all probes recovers a rooted minimum cut whenever $P_d$ meets an optimal side.
--
--   **Formalization Note.** Rooted and pair sides are the mission predicates `RootSide` and `PairSide`, minimum sides are `OptimalPair`, and flows on ordered pairs are bounded by `weight`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, schedule step 1 ('Probe its terminals by separate original r-to-terminal minimum cuts and retain the best shore') and the proof of Theorem 1.1 ('In the initial batch a full-graph r-to-t cut has value lambda').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem probe_flow_hits_optimum (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (T : Finset ℕ) (hT : T ⊆ G.vertices \ {r})
    -- S is an optimal rooted sink side, of value λ = cut G S
    (S : Finset ℕ) (hS : RootSide G r S) (hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y) :
    -- every probe r-to-t, t ∈ T, has value at least λ ...
    (∀ t ∈ T, ∀ X, PairSide G r t X → cut G S ≤ cut G X) ∧
    -- ... and if some probed terminal lies in S, its single fixed-pair flow returns a shore
    -- that is a global rooted optimum
    ((T ∩ S).Nonempty → ∃ t ∈ T, ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = cut G X ∧
      OptimalPair G r t X ∧ cut G X = cut G S ∧ ∀ Y, RootSide G r Y → cut G X ≤ cut G Y) := by sorry

end ChenCapacityTerminals.Exact.Sched
