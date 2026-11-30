-- Prove2me | Theorems.hex_fb.hex_3a.Thm_SPGT_crst_15_7
-- name    : SPGT.crst_15_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:01.565687+00:00
-- url     : https://prove2.me/theorems/fb3aebd4-1650-5dff-ad69-11e9fdcf3dd4
-- title:
--   CRST 15.7: a hole and an antihole share at most two vertices
-- statement:
--   Let $G\in F_6$, let $C$ be a hole of $G$ of length at least five and let $D$ be an antihole of $G$ (a hole of $\overline G$) of length at least five. Then $C$ and $D$ have at most two common vertices:
--
--   $$|V(C)\cap V(D)|\le 2.$$
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 166, Theorem 15.7

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT

theorem crst_15_7 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (C D : List V) (hC : IsHole G C) (hC5 : 5 ≤ C.length) (hD : IsHole Gᶜ D)
    (hD5 : 5 ≤ D.length) : {v | v ∈ C ∧ v ∈ D}.ncard ≤ 2 := by sorry

end SPGT
