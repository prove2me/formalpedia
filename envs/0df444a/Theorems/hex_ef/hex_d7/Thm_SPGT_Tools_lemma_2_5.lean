-- Prove2me | Theorems.hex_ef.hex_d7.Thm_SPGT_Tools_lemma_2_5
-- name    : SPGT.Tools.lemma_2_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:35.295157+00:00
-- url     : https://prove2.me/theorems/efd7166f-c3c3-5f17-8b4d-7174f406570e
-- title:
--   CRST 2.5
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Let $P=p_1\cdots p_n$ be a path in $G\setminus X$ of odd length with $p_1,p_n$ $X$-complete and no $X$-complete edge, and let $v$ be $X$-complete. Then either $v$ is adjacent to one of $p_1,p_2$, or the only neighbour of $v$ in $P^*$ is $p_{n-1}$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 62, 2.5 (the anticonnectivity of $X$, used in the proof via 2.1 and 2.2, is stated explicitly)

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

theorem lemma_2_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P) (hPX : ∀ v ∈ P, v ∉ X)
    (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u) (hw : P.getLast? = some w)
    (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X) (hno : ¬ HasCompleteEdge G X P)
    (v : V) (hv : IsCompleteTo G v X) :
    (∃ i x, i ≤ 1 ∧ P[i]? = some x ∧ G.Adj v x) ∨
      (∀ i x, 0 < i → i + 1 < P.length → P[i]? = some x → (G.Adj v x ↔ i + 2 = P.length)) := by sorry

end SPGT.Tools
