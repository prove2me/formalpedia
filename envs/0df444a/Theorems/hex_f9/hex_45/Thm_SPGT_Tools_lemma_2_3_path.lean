-- Prove2me | Theorems.hex_f9.hex_45.Thm_SPGT_Tools_lemma_2_3_path
-- name    : SPGT.Tools.lemma_2_3_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:28.828341+00:00
-- url     : https://prove2.me/theorems/f94572fa-df90-5e32-88a3-3909a5232437
-- title:
--   CRST 2.3 (path form)
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Let $P=p_0\cdots p_{n-1}$ be a path in $G\setminus X$ and let $Q=p_i\cdots p_j$ ($i\le j$) be a subpath whose ends are $X$-complete. Then either the number of $X$-complete edges of $Q$ has the same parity as the length $j-i$ of $Q$, or $p_i,p_j$ are the only $X$-complete vertices of $P$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 61, 2.3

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

theorem lemma_2_3_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P) (hPX : ∀ v ∈ P, v ∉ X)
    (i j : ℕ) (hij : i ≤ j) (hj : j < P.length)
    (hi' : ∀ v, P[i]? = some v → IsCompleteTo G v X) (hj' : ∀ v, P[j]? = some v → IsCompleteTo G v X) :
    ({t | i ≤ t ∧ t < j ∧ ∃ u w, P[t]? = some u ∧ P[t + 1]? = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard % 2 = (j - i) % 2) ∨
      (∀ t v, P[t]? = some v → IsCompleteTo G v X → t = i ∨ t = j) := by sorry

end SPGT.Tools
