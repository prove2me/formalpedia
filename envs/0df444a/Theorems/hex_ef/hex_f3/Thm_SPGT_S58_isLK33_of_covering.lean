-- Prove2me | Theorems.hex_ef.hex_f3.Thm_SPGT_S58_isLK33_of_covering
-- name    : SPGT.S58.isLK33_of_covering
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:45.424262+00:00
-- url     : https://prove2.me/theorems/eff32a24-fe69-5113-a946-bf193027e27f
-- title:
--   A graph equal to an appearance $L(K_{3,3})$ is $L(K_{3,3})$
-- statement:
--   Let $L(H_0)$ be an appearance of $J$ in a graph $G$ with $J\cong K_{3,3}$ and every branch of length one (so $H_0=K_{3,3}$). If every vertex of $G$ belongs to $L(H_0)$, then $G$ is isomorphic to $L(K_{3,3})$.
--
--   This is the first outcome of CRST 5.4 rephrased as the first conclusion of 5.2.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 76, proof of 5.2 assuming 5.4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem isLK33_of_covering {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) (hK : IsK33App J R)
    (hcov : ∀ x, x ∈ appVerts J R) : IsLK33 G := by sorry

end SPGT.S58
