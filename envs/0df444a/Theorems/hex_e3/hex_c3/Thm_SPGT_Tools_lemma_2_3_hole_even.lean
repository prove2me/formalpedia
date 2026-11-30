-- Prove2me | Theorems.hex_e3.hex_c3.Thm_SPGT_Tools_lemma_2_3_hole_even
-- name    : SPGT.Tools.lemma_2_3_hole_even
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:32.225425+00:00
-- url     : https://prove2.me/theorems/e3c3b98d-4bec-5971-ad9e-6907570240ec
-- title:
--   CRST 2.3 (holes)
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Let $C$ be a hole in $G\setminus X$. Then either $C$ has an even number of $X$-complete edges, or $C$ has exactly two $X$-complete vertices and they are adjacent.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 61, 2.3 (second assertion)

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

theorem lemma_2_3_hole_even {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (C : List V) (hC : IsHole G C) (hCX : ∀ v ∈ C, v ∉ X) :
    Even {t | t < C.length ∧ ∃ u w, cyc C t 0 = some u ∧ cyc C t 1 = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard ∨
      (∃ u w, G.Adj u w ∧ ∀ v ∈ C, IsCompleteTo G v X ↔ v = u ∨ v = w) := by sorry

end SPGT.Tools
