-- Prove2me | Theorems.hex_ec.hex_bc.Thm_Erdos910_Rudin_exists_sub_separator
-- name    : Erdos910.Rudin.exists_sub_separator
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:16.234333+00:00
-- url     : https://prove2.me/theorems/ecbcce66-de2e-5a03-9469-ba6232b72d91
-- title:
--   Rudin's Lemma 4, abstract form
-- statement:
--   Let $I$ be closed and $(c_i)_{i \in \iota}$ a countable family of subsets of $I$, each open in $I$. Then every separator $R$ of $I$ contains a separator $S \subseteq R$ such that
--   $$I \setminus S = D \cup F, \qquad \overline D \cap F = D \cap \overline F = \emptyset,$$
--   and $D$ and $F$ each meet every $c_i$ that meets $S$.
--
--   A *separator* (Rudin's separating set) of $K$ is a closed $F \subseteq K$ such that $K \setminus F$ is not connected (`IsSeparator`).
--
--   _Role:_ Lemma 4 of Rudin's paper, applied to the countably many sections.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Lemma4.lean#L105-L195

import Mathlib
import Definitions.hex_29.hex_db.Def_Rudin_Continuum_Lemma4

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.Lemma4

theorem Erdos910.Rudin.exists_sub_separator {I : Set E} (hI : IsClosed I) {ι : Type*} [Countable ι]
    (c : ι → Set E) (hc : ∀ i, ∃ O, IsOpen O ∧ c i = I ∩ O) {R : Set E}
    (hR : IsSeparator I R) :
    ∃ S ⊆ R, IsSeparator I S ∧ ∃ D F : Set E, I \ S = D ∪ F ∧ Disjoint (closure D) F ∧
      Disjoint D (closure F) ∧ ∀ i, (c i ∩ S).Nonempty → (D ∩ c i).Nonempty ∧ (F ∩ c i).Nonempty := by sorry
