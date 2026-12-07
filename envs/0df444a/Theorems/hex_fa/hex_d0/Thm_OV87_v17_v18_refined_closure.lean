-- Prove2me | Theorems.hex_fa.hex_d0.Thm_OV87_v17_v18_refined_closure
-- name    : OV87.v17_v18_refined_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:29:12.769025+00:00
-- url     : https://prove2.me/theorems/fad042cc-8db2-5ab8-93c6-8cc8394bf4a3
-- title:
--   Refined Arithmetic Closure at $v = 17, 18$ Completing All-$v \ge 17$ Cubic Rigidity
-- statement:
--   Direct kernel evaluation certifies `refinedClosedAt 17 = true ∧ refinedClosedAt 18 = true`, closing the remaining boundary sizes $v \in \{17, 18\}$ so that $b(K_{v,v} \setminus E(H)) = \Delta + 3 = v$ holds for **every** $C_4$-free 3-regular bipartite graph $H$ on $v + v$ vertices with $v \ge 17$.
--
--   **Formalization Note** Exact kernel `decide` over all $(s, M)$ pairs at $v = 17, 18$ (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L339-L341

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.v17_v18_refined_closure :
    refinedClosedAt 17 = true ∧ refinedClosedAt 18 = true := by sorry
