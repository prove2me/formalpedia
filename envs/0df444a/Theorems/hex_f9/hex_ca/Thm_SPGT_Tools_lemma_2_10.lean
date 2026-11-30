-- Prove2me | Theorems.hex_f9.hex_ca.Thm_SPGT_Tools_lemma_2_10
-- name    : SPGT.Tools.lemma_2_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:35.593124+00:00
-- url     : https://prove2.me/theorems/f9ca7f90-3642-5ad6-9021-7165cfed83f4
-- title:
--   CRST 2.10: hats and leaps for holes
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Let $C=c_0c_1\cdots c_{m-1}$ be a hole in $G\setminus X$ of length $m\ge 5$, and suppose $c_0$ and $c_{m-1}$ (an edge of $C$) are $X$-complete and no other vertex of $C$ is. Then either $X$ contains a hat for $C$ at $c_{m-1}c_0$ (a vertex whose only neighbours in $C$ are $c_0,c_{m-1}$), or $X$ contains a leap for $C$ at that edge, i.e. a leap for the path $c_0c_1\cdots c_{m-1}$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 64, 2.10

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.Tools

theorem lemma_2_10 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V) (hX : IsConnectedSet Gᶜ X)
    (C : List V) (hC : IsHole G C) (h5 : 5 ≤ C.length) (hCX : ∀ v ∈ C, v ∉ X)
    (hcomp : ∀ i v, C[i]? = some v → (IsCompleteTo G v X ↔ i = 0 ∨ i + 1 = C.length)) :
    (∃ x ∈ X, ∀ i v, C[i]? = some v → (G.Adj x v ↔ i = 0 ∨ i + 1 = C.length)) ∨
      (∃ a ∈ X, ∃ b ∈ X, IsLeap G C a b) := by sorry

end SPGT.Tools
