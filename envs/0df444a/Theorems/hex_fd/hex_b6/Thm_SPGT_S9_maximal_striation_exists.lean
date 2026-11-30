-- Prove2me | Theorems.hex_fd.hex_b6.Thm_SPGT_S9_maximal_striation_exists
-- name    : SPGT.S9.maximal_striation_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:04.566135+00:00
-- url     : https://prove2.me/theorems/fdb6021e-fa11-570a-b43f-32eda77476a2
-- title:
--   A degenerate appearance of $K_4$ yields a maximal striation
-- statement:
--   Let $G$ be a Berge graph in which $K_4$ appears, and suppose every appearance of $K_4$ in $G$ is degenerate. Then $G$ admits a maximal striation $L=(A_1,\dots,A_m;\ C_1,\dots,C_n;\ B_{ij};\ X,Y,Z)$ in the sense of CRST Section 9.
--
--   In the proof of 9.6, a degenerate appearance of $K_4$ provides a striation (with $m=n=2$), and since $G$ is finite a striation maximizing the number of vertices covered exists; this is the striation analyzed by 9.4 and 9.5.
--
--   **Formalization Note.** Striations and maximality use the mission's `StrongPerfectGraph.DoubleSplit` definitions `Striation`, `IsMaximalStriation`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 113-116, definitions of striation preceding Theorem 9.4 and proof of Theorem 9.6

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

namespace SPGT.S9

theorem maximal_striation_exists {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hA : Appears (⊤ : SimpleGraph (Fin 4)) G)
    (hdeg : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G) :
    ∃ L : Striation V, IsMaximalStriation G L := by sorry

end SPGT.S9
