-- Prove2me | Theorems.hex_e1.hex_a4.Thm_SPGT_S58_crst_8_5_claim2
-- name    : SPGT.S58.crst_8_5_claim2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:40:16.644893+00:00
-- url     : https://prove2.me/theorems/e1a47cc3-fa28-5a05-9ccc-866a80246321
-- title:
--   CRST 8.5, claim (2): the attachments are not all at one vertex of J
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $(S,N)$ a maximal $J$-strip system in $G$, with $V(S,N)=\bigcup_{uv\in E(J)}S_{uv}$. Assume that no $J$-enlargement has a nondegenerate appearance in $G$, that $(S,N)$ is nondegenerate if $J=K_4$, and that every choice of rungs forms an appearance of $J$, nondegenerate if $J=K_4$. Let $F\subseteq V(G)\setminus V(S,N)$ be connected, such that for every $f\in F$ and every choice of rungs the neighbours of $f$ do not saturate the line graph formed (claim (1) of 8.5), and such that every connected proper subset of $F$ has local attachments in $V(S,N)$ (minimality). Let $X$ be the set of attachments of $F$ in $V(S,N)$ and suppose $X$ is not local (neither contained in some $N_v$ nor in some strip $S_{uv}$).
--
--   Then there is no vertex $v$ of $J$ such that
--   $$X\subseteq\bigcup\{S_{uv}: uv\in E(J)\}.$$
--
--   This is claim (2) in the proof of CRST 8.5. Its proof applies CRST 5.8 to a suitable choice of rungs and uses the maximality of the strip system.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, pp. 102-103, proof of 8.5, claim (2)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_8_5_claim2 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (hX : ¬ IsLocal J S N (attachments G F (ssVerts J S))) :
    ¬ ∃ v, ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v := by sorry

end SPGT.S58
