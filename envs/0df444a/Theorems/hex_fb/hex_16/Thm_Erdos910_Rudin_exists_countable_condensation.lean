-- Prove2me | Theorems.hex_fb.hex_16.Thm_Erdos910_Rudin_exists_countable_condensation
-- name    : Erdos910.Rudin.exists_countable_condensation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:30.127012+00:00
-- url     : https://prove2.me/theorems/fb16bbf1-e84e-5aa9-892d-0b64a914d933
-- title:
--   All but countably many points are condensation points
-- statement:
--   In a second countable space, every set $Y$ has a countable subset $C \subseteq Y$ such that every $y \in Y \setminus C$ is a condensation point of $Y$: every open neighbourhood $U$ of $y$ meets $Y$ in an uncountable set.
--
--   _Role:_ a standard topological lemma used in Rudin's induction.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Construction.lean#L19-L30

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin

theorem Erdos910.Rudin.exists_countable_condensation {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (Y : Set X) :
    ∃ C ⊆ Y, C.Countable ∧ ∀ y ∈ Y \ C, ∀ U, IsOpen U → y ∈ U → ¬ (U ∩ Y).Countable := by sorry
