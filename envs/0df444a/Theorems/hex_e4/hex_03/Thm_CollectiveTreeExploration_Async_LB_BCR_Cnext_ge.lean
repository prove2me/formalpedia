-- Prove2me | Theorems.hex_e4.hex_03.Thm_CollectiveTreeExploration_Async_LB_BCR_Cnext_ge
-- name    : CollectiveTreeExploration.Async.LB.BCR.Cnext_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:44.793198+00:00
-- url     : https://prove2.me/theorems/e4037150-fc9b-593c-9a25-08ea2d122c35
-- title:
--   The BCR23 recursion gains $\gamma\sqrt C$
-- statement:
--   For real $C\ge1$ and an integer $D\ge1$, with $\gamma=1/2112$,
--   $$\mathrm{Cnext}(C,D)\ \ge\ C+\gamma\sqrt C .$$
--
--   This is the recursion $C_{w+1}\ge C_w+\Omega(\sqrt{C_w})$ of BCR23 §3.4, which yields $C_w=\Omega(w^2)$.
--
--   **Formalization Note** The objects (random instances $\mathrm{Adv}$, expected cost $E$, escape-price cost $\mathrm{scost}$, sub-feasibility, $\mathrm{Hard}$, `gen1`, `genSucc`, `Gf`, `mOf`, `eOf`, `Dnext`, `Cnext`, $\gamma$) are defined in `Def_CollectiveTreeExploration_Async_LB_BCR`; instances, layers, transport costs and depths are those of `Def_CollectiveTreeExploration_Async_LB_Traversal`.
-- source:
--   Bubeck–Coester–Rabani, 'The Randomized k-Server Conjecture Is False!' (STOC 2023, arXiv:2211.05753), §3.4 (Selecting the parameters and conclusion, p. 10).

import Mathlib
import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR

namespace CollectiveTreeExploration.Async.LB.BCR

open scoped BigOperators

/-- S4: the recursion gains `γ √C`. -/
theorem Cnext_ge (C : ℝ) (D : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    C + γ * Real.sqrt C ≤ Cnext C D := by sorry

end CollectiveTreeExploration.Async.LB.BCR
