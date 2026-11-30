-- Prove2me | Theorems.hex_fc.hex_75.Thm_OAI_Barnette_Network_independent_edges_bound
-- name    : OAI.Barnette.Network.independent_edges_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T02:50:40.552013+00:00
-- url     : https://prove2.me/theorems/fc754405-992b-426b-bef3-379973bedf8b
-- title:
--   A forest has at most $|U|-1$ edges inside a nonempty vertex set $U$
-- statement:
--   Let $N$ be a finite oriented network with vertex set $V$ and edge set $E$, every edge $e$ having a tail $\operatorname{tail}(e)$ and a head $\operatorname{head}(e)$. Let $\partial_N:\mathbb{R}^E\to\mathbb{R}^V$, $(\partial_N x)(v)=\sum_{\operatorname{head}(e)=v}x_e-\sum_{\operatorname{tail}(e)=v}x_e$, be its boundary map, and suppose $\partial_N$ is injective; this says that $N$ carries no nonzero circulation, i.e. $N$ is a forest without loops or parallel edges. Let $S\subseteq E$ and let $U\subseteq V$ be a nonempty set such that every edge of $S$ has both its tail and its head in $U$. Then
--
--   $$|S|+1\le|U|.$$
--
--   This is the familiar bound that a forest on $n\ge1$ vertices has at most $n-1$ edges, stated for the edges of $S$ inside $U$ and with the forest condition expressed through the boundary map. It supplies the Hall-type inequality used to extract perfect matchings from forests.
--
--   **Formalization Note** The hypothesis is `Function.Injective N.boundary`, where `N.boundary` is the linear map given by the signed incidence matrix; $S$ and $U$ are `Finset`s.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/Hamiltonian/Matching.lean#L183-L214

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

open OAI OAI.Barnette OAI.Barnette.Network
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)

theorem OAI.Barnette.Network.independent_edges_bound (hi : Function.Injective N.boundary)
    (S : Finset E) (U : Finset V) (hne : U.Nonempty)
    (hU : ∀ e ∈ S, N.tail e ∈ U ∧ N.head e ∈ U) : S.card + 1 ≤ U.card := by sorry
