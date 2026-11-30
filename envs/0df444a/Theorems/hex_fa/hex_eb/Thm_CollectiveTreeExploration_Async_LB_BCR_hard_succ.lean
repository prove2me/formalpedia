-- Prove2me | Theorems.hex_fa.hex_eb.Thm_CollectiveTreeExploration_Async_LB_BCR_hard_succ
-- name    : CollectiveTreeExploration.Async.LB.BCR.hard_succ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:51.627138+00:00
-- url     : https://prove2.me/theorems/faeb1330-0ae9-50d1-a25b-f75030f9947a
-- title:
--   Inductive step of the BCR23 construction: $C_{w+1}=\mathrm{Cnext}(C,D)$
-- statement:
--   Let $w\ge1$, $C\ge1$ and $D\ge1$, and suppose $G$ is a hard family of width $w$, ratio $C$ and depth $D$ with escape price, i.e. $\mathrm{Hard}(w,C,D,G)$. Let $m=\lceil C\rceil+1024$ and $e=\lceil CD\rceil$. Then the two-branch construction $\mathrm{genSucc}(G,m,e)$ is a hard family of width $w+1$, depth $D'=1+e+3m^2D$ and ratio
--   $$C'=\frac{C\,D\,\big(m^2+m\,\mathrm{Gf}_m(m,0,0)\big)}{D'},$$
--   where $\mathrm{Gf}_m(m,0,0)$ is the expected number of copies the survivor branch has to traverse in stages 2 and 3, plus half the number of stage-2 phases.
--
--   This is the inductive step of BCR23 §3. The construction consists of two branches, $m^2$ alternating stage-1 copies at scale $s$ (§3.6), $m$ fair-coin stage-2 copies at scale $sm$, deletion of the branch that advanced more, and stage-3 copies on the survivor. The escape-price formulation (§3.5) is what controls algorithms that abort a copy.
--
--   **Formalization Note** The objects (random instances $\mathrm{Adv}$, expected cost $E$, escape-price cost $\mathrm{scost}$, sub-feasibility, $\mathrm{Hard}$, `gen1`, `genSucc`, `Gf`, `mOf`, `eOf`, `Dnext`, `Cnext`, $\gamma$) are defined in `Def_CollectiveTreeExploration_Async_LB_BCR`; instances, layers, transport costs and depths are those of `Def_CollectiveTreeExploration_Async_LB_Traversal`.
-- source:
--   Bubeck–Coester–Rabani, 'The Randomized k-Server Conjecture Is False!' (STOC 2023, arXiv:2211.05753), §3.2–3.6 (pp. 8–11): stages 1–3, cost analysis, escape price §3.5, layered graph traversal §3.6.

import Mathlib
import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR

namespace CollectiveTreeExploration.Async.LB.BCR

open scoped BigOperators

/-- S2: one level of the BCR recursion. -/
theorem hard_succ (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (hw : 1 ≤ w) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    Hard (w + 1) (Cnext C D) (Dnext C D) (genSucc G (mOf C) (eOf C D)) := by sorry

end CollectiveTreeExploration.Async.LB.BCR
