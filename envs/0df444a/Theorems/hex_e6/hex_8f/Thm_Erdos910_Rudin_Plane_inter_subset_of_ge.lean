-- Prove2me | Theorems.hex_e6.hex_8f.Thm_Erdos910_Rudin_Plane_inter_subset_of_ge
-- name    : Erdos910.Rudin.Plane.inter_subset_of_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:40.828072+00:00
-- url     : https://prove2.me/theorems/e68f3b6e-11bc-58b7-b8d5-5a352ffe9fb0
-- title:
--   Rudin 1.5 (d) when V is the coarser section
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). Let $U, V$ be sections with $U$ taken $d$ stages after $V$, let $V'$ be the section of a piece of the chart of $V$ at depth $d$ (`pieceSection`), $Y$ a strip of $V'$ and $Z$ a strip of $U$ such that every strip of $Z$ meets $Y$. Then
--   $$Z \cap V' \subseteq Y.$$
--
--   _Role:_ the other case of Rudin 1.5 (d).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L294-L339

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.inter_subset_of_ge {U V Y Z : Section Q} {d : ℕ} (hd : U.k = V.k + d) {pc : Piece}
    (hpc : pc ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d)
    (hY : Y.IsStrip (pieceSection V (isPiece_of_mem (Section.runI V) d pc hpc)))
    (hZ : Z.IsStrip U)
    (hmeet : ∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) :
    Z.carrier ∩ (pieceSection V (isPiece_of_mem (Section.runI V) d pc hpc)).carrier ⊆
      Y.carrier := by sorry
