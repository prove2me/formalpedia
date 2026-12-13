-- Prove2me | Theorems.hex_e9.hex_20.Thm_Erdos910_Rudin_Plane_strip_mem_G
-- name    : Erdos910.Rudin.Plane.strip_mem_G
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:40.552006+00:00
-- url     : https://prove2.me/theorems/e92058c9-2a8e-54cb-b444-cddcae05bce4
-- title:
--   Strips of members of G(S) are in G(S)
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). If $U \in G(S)$ and $V$ is a strip of $U$, then
--   $$V \in G(S).$$
--
--   _Role:_ Rudin 1.5 (c), first part.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/StripG.lean#L159-L447

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.strip_mem_G {S : Set E} {U V : Section Q} (hU : U ∈ Q.G S) (hV : V.IsStrip U) :
    V ∈ Q.G S := by sorry
