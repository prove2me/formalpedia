-- Prove2me | Theorems.hex_fa.hex_45.Thm_Erdos910_Rudin_composant_subset_iUnion_piece
-- name    : Erdos910.Rudin.composant_subset_iUnion_piece
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.563613+00:00
-- url     : https://prove2.me/theorems/fa45a751-da88-5967-ac36-f3b7a2ba647c
-- title:
--   Composants are countable unions of closed pieces
-- statement:
--   Let $q : \mathbb{N} \to E$ have dense range in $K$ and $p \in E$. Then
--   $$\operatorname{comp}_K(p) \subseteq \bigcup_{m, n \in \mathbb{N}} \operatorname{piece}\big(K, q_m, \tfrac{1}{n+1}, p\big),$$
--   where $\operatorname{piece}(K, q, \varepsilon, p)$ (`piece`) is the closure of the connected component of $p$ in $K \setminus B(q, \varepsilon)$.
--
--   _Role:_ writes a composant as a countable union of closed sets.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Composants.lean#L26-L44

import Mathlib
import Definitions.hex_66.hex_69.Def_Rudin_Composants

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E] {K : Set E}

theorem Erdos910.Rudin.composant_subset_iUnion_piece (q : ℕ → E) (hqd : K ⊆ closure (range q)) (p : E) :
    composant K p ⊆ ⋃ (m : ℕ) (n : ℕ), piece K (q m) (1 / ((n : ℝ) + 1)) p := by sorry
