-- Prove2me | Theorems.hex_db.hex_b2.Thm_Erdos910_Rudin_Plane_exists_strip_local
-- name    : Erdos910.Rudin.Plane.exists_strip_local
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:27.323255+00:00
-- url     : https://prove2.me/theorems/dbb2c125-0ed4-5060-b0d8-232729b60a9a
-- title:
--   Local connectedness inside strips
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). Let $V$ be a section, $p \in V$ and $O$ an open neighbourhood of $p$. Then $V$ has a strip $X$ such that every $q \in X$ lies on a preconnected $C \subseteq X$ meeting $O$.
--
--   _Role:_ used in Lemma 2.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L109-L160

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_local (V : Section Q) {p : E} (hp : p ∈ V.carrier) {O : Set E}
    (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ X : Section Q, X.IsStrip V ∧ ∀ q ∈ X.carrier, ∃ C : Set E, IsPreconnected C ∧ q ∈ C ∧
      C ⊆ X.carrier ∧ (C ∩ O).Nonempty := by sorry
