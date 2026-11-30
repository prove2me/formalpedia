-- Prove2me | Theorems.hex_e9.hex_81.Thm_ChenCapacityTerminals_Exact_Checks_ratio_test_one_oracle_call
-- name    : ChenCapacityTerminals.Exact.Checks.ratio_test_one_oracle_call
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:14.44807+00:00
-- url     : https://prove2.me/theorems/e9810615-f552-5085-8134-26cd1fbae8f7
-- title:
--   Ratio test with one exact oracle call: the sign of $qf(Y)-pb(Y)$ at the answer compares $p/q$ with $\min f/b$
-- statement:
--   This is the ratio test of Appendix C of the source, carried out with one call to an exact fixed-pair oracle: "A separate implementation finds the minimum of $f(Y)/b(Y)$ over all positive-mass missed sets. For a candidate ratio $p/q$, one integer cut minimizes $qf(Y)-pb(Y)$. A negative optimum gives a strictly lower ratio and zero certifies optimality."
--
--   Let $O$ be a lawful exact oracle and $G$ a valid network with vertex set $V$, cut function $f$, root $r\in V$ and masses $b$. Let $p\ge0$, $q>0$, and let $z\notin V$ be fresh. Let $H$ be $G$ with:
--   - every arc capacity multiplied by $q$;
--   - an arc $v\to z$ of capacity $p\,b(v)$ added for each nonroot $v$.
--
--   Let $Y$ be the oracle's $r$–$z$ shore in $H$ with $z$ removed. Then:
--   1. if $qf(Y)-pb(Y)<0$, then $Y$ is a rooted sink side of $G$ with $b(Y)>0$ and
--   $$
--   \frac{f(Y)}{b(Y)}<\frac pq ;
--   $$
--   2. if $qf(Y)-pb(Y)\ge0$, then every rooted sink side $X$ with $b(X)>0$ satisfies
--   $$
--   \frac pq\le\frac{f(X)}{b(X)} .
--   $$
--
--   So the sign of the objective at a single oracle answer decides whether $p/q$ exceeds the minimum ratio, and in the negative case exhibits a witness.
--
--   **Formalization Note.** The oracle is the mission's `LawfulExactOracle`, queried at `⟨H, r, z⟩`. The answer's shore is `(O ⟨H, r, z⟩).shore`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix C 'Computational checks', Terminal construction (p. 16): 'For a candidate ratio p/q, one integer cut minimizes qf(Y) - pb(Y). A negative optimum gives a strictly lower ratio and zero certifies optimality.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Checks

theorem ratio_test_one_oracle_call (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (G : Network) (hV : G.Valid)
    (r z : ℕ) (hr : r ∈ G.vertices) (hz : z ∉ G.vertices) (b : ℕ → ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    let H : Network := ⟨insert z G.vertices,
      G.arcs.map (fun e => ⟨e.tail, e.head, q * e.capacity⟩) ++
        (G.vertices \ {r}).toList.map fun v => ⟨v, z, p * b v⟩⟩
    -- one oracle call on H; remove z from its r--z shore
    let Y : Finset ℕ := (O ⟨H, r, z⟩).shore.erase z
    -- a negative objective exhibits a positive-mass rooted side of ratio below p/q ...
    (q * cut G Y - p * mass b Y < 0 →
      RootSide G r Y ∧ 0 < mass b Y ∧ cut G Y / mass b Y < p / q) ∧
    -- ... and a nonnegative one certifies that p/q is at most every ratio f(X)/b(X)
    (0 ≤ q * cut G Y - p * mass b Y →
      ∀ X, RootSide G r X → 0 < mass b X → p / q ≤ cut G X / mass b X) := by sorry

end ChenCapacityTerminals.Exact.Checks
