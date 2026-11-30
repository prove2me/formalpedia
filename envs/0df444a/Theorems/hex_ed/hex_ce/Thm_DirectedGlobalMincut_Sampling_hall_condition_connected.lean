-- Prove2me | Theorems.hex_ed.hex_ce.Thm_DirectedGlobalMincut_Sampling_hall_condition_connected
-- name    : DirectedGlobalMincut.Sampling.hall_condition_connected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:03:15.182839+00:00
-- url     : https://prove2.me/theorems/edce243b-7c55-5269-903f-7dc447b6f774
-- title:
--   Hall's condition $|N_R(F)|\ge|F|$ for any connected spanning arc set $R$
-- statement:
--   Hall's condition for swaps holds for every connected spanning arc set, not only for arborescences.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$, and for an arc $e$ let $P_T(e)$ be the set of tree arcs on the undirected path in $T$ between the endpoints of $e$. Let $R$ be any set of arcs that connects all vertices when directions are ignored. Then for every $F\subseteq T$,
--   $$\big|\{\,e\in R:\ P_T(e)\cap F\neq\emptyset\,\}\big|\ \ge\ |F| .$$
--
--   In the proof of Claim 4.2 this is applied to a second $r$-arborescence $R$. The argument there, "$R$ connects the $|F|+1$ components of $T\setminus F$", uses only undirected connectivity of $R$, and this statement records that generality. Combined with Hall's theorem, every connected spanning arc set $R$ admits an injection $f\mapsto\sigma(f)\in R$ with $f\in P_T(\sigma(f))$, i.e. a system of distinct single swaps.
--
--   **Formalization Note** Undirected connectivity is `UndirectedReach G R u v` for all vertices $u,v$; $P_T(e)$ is `pathEdges G T e`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, proof of Claim 4.2, p. 7: 'As R connects these components, |N(F)| >= |F|'; generalized from an r-arborescence R to any arc set R that is connected as an undirected spanning subgraph; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem hall_condition_connected {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hR : ∀ u v, UndirectedReach G R u v)
    (F : Finset (Fin m)) (hF : F ⊆ T) :
    F.card ≤ (R.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e)).card := by sorry

end DirectedGlobalMincut.Sampling
