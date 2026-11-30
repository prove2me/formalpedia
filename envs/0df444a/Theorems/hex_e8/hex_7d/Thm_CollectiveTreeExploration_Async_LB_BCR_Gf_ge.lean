-- Prove2me | Theorems.hex_e8.hex_7d.Thm_CollectiveTreeExploration_Async_LB_BCR_Gf_ge
-- name    : CollectiveTreeExploration.Async.LB.BCR.Gf_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:45.446353+00:00
-- url     : https://prove2.me/theorems/e87db2bd-c4c1-51c1-8165-abe479e357f8
-- title:
--   Anticoncentration: $\mathrm{Gf}_m(m,0,0)\ge 2m+\sqrt m/8$
-- statement:
--   For $m\ge1$ let $\mathrm{Gf}_m(r,n_L,n_R)$ be defined by $\mathrm{Gf}_m(0,n_L,n_R)=2m-\min(n_L,n_R)$ and
--   $$\mathrm{Gf}_m(r+1,n_L,n_R)=\tfrac12+\tfrac12\big(\mathrm{Gf}_m(r,n_L+1,n_R)+\mathrm{Gf}_m(r,n_L,n_R+1)\big).$$
--   Then
--   $$\mathrm{Gf}_m(m,0,0)\ \ge\ 2m+\frac{\sqrt m}{8}.$$
--
--   Equivalently, $\mathrm{Gf}_m(m,0,0)=2m+\tfrac12\mathbb E|S_m|$, where $S_m$ is a sum of $m$ independent random signs, and $\mathbb E|S_m|\ge\sqrt m/4$. This replaces the Berry–Esseen step of BCR23 §3.3 (stage 3): with $m$ fair coins, the branch that advances less lags by $\Omega(\sqrt m)$ copies in expectation.
--
--   **Formalization Note** The objects (random instances $\mathrm{Adv}$, expected cost $E$, escape-price cost $\mathrm{scost}$, sub-feasibility, $\mathrm{Hard}$, `gen1`, `genSucc`, `Gf`, `mOf`, `eOf`, `Dnext`, `Cnext`, $\gamma$) are defined in `Def_CollectiveTreeExploration_Async_LB_BCR`; instances, layers, transport costs and depths are those of `Def_CollectiveTreeExploration_Async_LB_Traversal`.
-- source:
--   Bubeck–Coester–Rabani, 'The Randomized k-Server Conjecture Is False!' (STOC 2023, arXiv:2211.05753), §3.3 (Stage 3, p. 10; Berry–Esseen Theorem 21, p. 41).

import Mathlib
import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR

namespace CollectiveTreeExploration.Async.LB.BCR

open scoped BigOperators

/-- S3: anticoncentration of the random walk. -/
theorem Gf_ge (m : ℕ) (hm : 1 ≤ m) : 2 * (m : ℝ) + Real.sqrt m / 8 ≤ Gf m m 0 0 := by sorry

end CollectiveTreeExploration.Async.LB.BCR
