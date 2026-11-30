-- Prove2me | Theorems.hex_e3.hex_f2.Thm_OAI_Barnette_PlaneEmbedding_branch_disjoint
-- name    : OAI.Barnette.PlaneEmbedding.branch_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T03:08:15.494004+00:00
-- url     : https://prove2.me/theorems/e3f2d230-27b2-4181-9b31-43f61cc3a4f1
-- title:
--   Branches of distinct vertices in a plane embedding are disjoint
-- statement:
--   Let $G$ be a simple graph on a vertex set $V$. A *plane embedding* of $G$ consists of an injective map $P:V\to\mathbb{R}^2$ and, for every ordered pair $(v,w)$ of adjacent vertices, an injective continuous path $\gamma_{vw}:[0,1]\to\mathbb{R}^2$ with $\gamma_{vw}(0)=P(v)$ and $\gamma_{vw}(1)=P(w)$, such that (i) $\gamma_{wv}(t)=\gamma_{vw}(1-t)$; (ii) $\gamma_{vw}(t)=P(z)$ only if $t=0$ and $z=v$, or $t=1$ and $z=w$; (iii) if $\gamma_{vw}(t)=\gamma_{xy}(s)$ with $t,s\in(0,1)$, then $(x,y)=(v,w)$ or $(x,y)=(w,v)$. A *dart* is an ordered pair $d=(v,w)$ of adjacent vertices, with $\gamma_d=\gamma_{vw}$. The *branch* of a vertex $v$ is the vertex point together with the first thirds of all arcs leaving $v$,
--   $$\operatorname{Br}(v)=\{P(v)\}\cup\bigcup_{w\ \text{adjacent to}\ v}\gamma_{vw}\bigl([0,\tfrac13]\bigr).$$
--
--   **Theorem.** Fix a plane embedding of $G$. For any two distinct vertices $v\neq w$,
--
--   $$
--   \operatorname{Br}(v)\cap\operatorname{Br}(w)=\varnothing .
--   $$
--
--   No finiteness of $V$ is needed. Branches are small connected neighbourhoods of the vertices inside the drawing; their pairwise disjointness is one of the separation properties that survive thickening and discretization by square cells, and so produce disjoint connected vertex sets in the square grid representing the vertices of $G$.
--
--   **Formalization Note** The embedding is `E : PlaneEmbedding G` with fields `point` and `arc`; darts are Mathlib's `G.Dart`, the arc of a dart is `E.curve d`, and the branch is `E.branch v`, with the parameter $\tfrac13$ as an element of `unitInterval`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/Hamiltonian/Traces.lean#L103-L125

import Mathlib
import Definitions.hex_cb.hex_54.Def_BarnetteHamiltonian
import Definitions.hex_bd.hex_87.Def_OAI_Combinatorics_Hamiltonian_Network
import Definitions.hex_e7.hex_56.Def_OAI_Combinatorics_Hamiltonian_CutSpaces
import Definitions.hex_c6.hex_23.Def_OAI_Combinatorics_Hamiltonian_FlowCircuits
import Definitions.hex_83.hex_82.Def_OAI_Combinatorics_Hamiltonian_Bonds
import Definitions.hex_7f.hex_4e.Def_OAI_Combinatorics_Hamiltonian_Quotients
import Definitions.hex_2d.hex_92.Def_OAI_Combinatorics_Hamiltonian_DiskRegions
import Definitions.hex_39.hex_ba.Def_OAI_Combinatorics_Hamiltonian_StateDisk
import Definitions.hex_e7.hex_40.Def_OAI_Combinatorics_Hamiltonian_Circulation
import Definitions.hex_ea.hex_dc.Def_OAI_Combinatorics_Hamiltonian_TriangleSystem
import Definitions.hex_08.hex_4a.Def_OAI_Combinatorics_Hamiltonian_ColoredDual
import Definitions.hex_e6.hex_f7.Def_OAI_Combinatorics_Hamiltonian_CycleReversal
import Definitions.hex_f0.hex_88.Def_OAI_Combinatorics_Hamiltonian_PairPhases
import Definitions.hex_93.hex_5f.Def_OAI_Combinatorics_Hamiltonian_PairPolynomials
import Definitions.hex_f3.hex_3f.Def_OAI_Combinatorics_Hamiltonian_Forest
import Definitions.hex_1d.hex_7f.Def_OAI_Combinatorics_Hamiltonian_Contraction
import Definitions.hex_94.hex_12.Def_OAI_Combinatorics_Hamiltonian_MinorDuality
import Definitions.hex_35.hex_5b.Def_OAI_Combinatorics_Hamiltonian_BMatching
import Definitions.hex_f2.hex_62.Def_OAI_Combinatorics_Hamiltonian_Matching
import Definitions.hex_9b.hex_e7.Def_OAI_Combinatorics_Hamiltonian_ForestMatching
import Definitions.hex_20.hex_71.Def_OAI_Combinatorics_Hamiltonian_ThreeCuts
import Definitions.hex_ef.hex_68.Def_OAI_Combinatorics_Hamiltonian_Gluing
import Definitions.hex_8c.hex_b0.Def_OAI_Combinatorics_Hamiltonian_Traces

open OAI OAI.Barnette OAI.Barnette.PlaneEmbedding
variable {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G)

theorem OAI.Barnette.PlaneEmbedding.branch_disjoint {v w : V} (hvw : v ≠ w) :
    Disjoint (E.branch v) (E.branch w) := by sorry
