-- Prove2me | Theorems.hex_dd.hex_e0.Thm_SPGT_S14_cube_of_double_diamond
-- name    : SPGT.S14.cube_of_double_diamond
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:44.47813+00:00
-- url     : https://prove2.me/theorems/dde0124b-713a-5063-828c-22173c6e2c99
-- title:
--   A double diamond yields a maximal cube
-- statement:
--   Let $G$ be a graph containing a double diamond as an induced subgraph. Then $G$ contains a maximal cube $(A,B,C,D)$.
--
--   Indeed, with the double diamond on $a_1,\dots,a_4,b_1,\dots,b_4$, the quadruple $(\{a_1,a_2\},\{b_1,b_2\},\{a_3,a_4\},\{b_3,b_4\})$ is a cube with all parts of size two, and any cube is contained in a maximal one since $G$ is finite. This is the first step of the proof of CRST 14.3.
--
--   **Formalization Note.** Cubes, attachments and the minor/major shapes are the definitions of `SPGT_S14_Cube`; $F_5$ and the double diamond are from `SPGT_Core`; proper 2-joins and balanced skew partitions are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, §14 p. 155 ("If G contains a double diamond, then it contains a cube in which A, B, C, D all have two elements") and p. 160, proof of 14.3

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S14

theorem cube_of_double_diamond {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hD : ContainsDoubleDiamond G) : ∃ A B C D : Set V, IsMaximalCube G A B C D := by sorry

end SPGT.S14
