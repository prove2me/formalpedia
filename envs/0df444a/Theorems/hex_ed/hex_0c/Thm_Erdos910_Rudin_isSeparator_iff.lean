-- Prove2me | Theorems.hex_ed.hex_0c.Thm_Erdos910_Rudin_isSeparator_iff
-- name    : Erdos910.Rudin.isSeparator_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:09.770736+00:00
-- url     : https://prove2.me/theorems/ed0cef01-08ad-5585-a971-243c0ae6f9bf
-- title:
--   Separators are Rudin's separating sets
-- statement:
--   In a completely normal space, for sets $K, F$,
--   $$F \text{ is a separator of } K \iff F \text{ is closed},\ F \subseteq K \text{ and } K \setminus F \text{ is not preconnected}.$$
--   Here a separator (`IsSeparator`) is a closed $F \subseteq K$ such that $K \setminus F$ is covered by two disjoint open sets, each meeting $K \setminus F$.
--
--   _Role:_ matches the formal definition with the notion used in Rudin's paper.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Separators.lean#L82-L114

import Mathlib
import Definitions.hex_8a.hex_a2.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]

theorem Erdos910.Rudin.isSeparator_iff [T5Space E] {K F : Set E} :
    IsSeparator K F ↔ IsClosed F ∧ F ⊆ K ∧ ¬ IsPreconnected (K \ F) := by sorry
