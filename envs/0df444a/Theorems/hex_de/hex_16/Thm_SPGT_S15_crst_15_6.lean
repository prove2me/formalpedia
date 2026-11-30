-- Prove2me | Theorems.hex_de.hex_16.Thm_SPGT_S15_crst_15_6
-- name    : SPGT.S15.crst_15_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:26:05.613324+00:00
-- url     : https://prove2.me/theorems/de1696cb-71b7-5758-922e-13a6e584a646
-- title:
--   CRST 15.6: a hole meeting an even antipath
-- statement:
--   Let $G\in\mathcal F_6$ (Berge, no appearance of $K_4$ in $G$ or $\overline G$, no long prism in $G$ or $\overline G$, no double diamond in $G$). Let $C$ be a hole of $G$ of length at least $6$ with vertices $p_1,\dots,p_m$ in order, and let $Q$ be an antipath with vertices $p_1,q_1,\dots,q_n,p_2$ in order, of even length at least $4$ (so $n\ge 3$ is odd). Then there is at most one vertex in $\{p_3,\dots,p_m\}$ that is complete to $\{q_1,\dots,q_{n-1}\}$ or to $\{q_2,\dots,q_n\}$, and any such vertex is $p_3$ or $p_m$.
--
--   This strengthens CRST 3.3 (the auxiliary vertex $z$ is no longer needed) and is the key step in the proof of 15.7, that a hole and an antihole of length at least $5$ share at most two vertices.
--
--   **Formalization Note** $C$ is a list with `C[0]` $=p_1$, `C[1]` $=p_2$; the antipath is `p1 :: (Q ++ [p2])`, an induced path of $\overline G$, with interior `Q` $=[q_1,\dots,q_n]$, so $\{q_1,\dots,q_{n-1}\}$ is `Q.dropLast` and $\{q_2,\dots,q_n\}$ is `Q.tail`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Mathematics 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, Section 15, statement 15.6 (pp. 164-165)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.S15

theorem crst_15_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : SPGT.F6 G)
    (C : List V) (hC : IsHole G C) (h6 : 6 ≤ C.length) (p1 p2 : V) (hp1 : C[0]? = some p1)
    (hp2 : C[1]? = some p2) (Q : List V) (hQ : IsInducedPath Gᶜ (p1 :: (Q ++ [p2])))
    (hQe : Odd Q.length) (hQ3 : 3 ≤ Q.length) :
    let S : Set V := {v | (∃ i, 2 ≤ i ∧ C[i]? = some v) ∧
      ((∀ q ∈ Q.dropLast, G.Adj v q) ∨ (∀ q ∈ Q.tail, G.Adj v q))}
    S.Subsingleton ∧ ∀ v ∈ S, C[2]? = some v ∨ C.getLast? = some v := by sorry

end SPGT.S15
