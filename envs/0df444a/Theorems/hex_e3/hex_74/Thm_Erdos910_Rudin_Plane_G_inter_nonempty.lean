-- Prove2me | Theorems.hex_e3.hex_74.Thm_Erdos910_Rudin_Plane_G_inter_nonempty
-- name    : Erdos910.Rudin.Plane.G_inter_nonempty
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:02.486366+00:00
-- url     : https://prove2.me/theorems/e3748b3c-479b-598b-a0ae-a431ab256d59
-- title:
--   Members of G(S) meet S
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). If $U \in G(S)$, then
--   $$S \cap U \ne \emptyset.$$
--
--   _Role:_ the two sides of $U \setminus S$ cannot meet, since $U$ is connected along its arcs.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Sections.lean#L62-L179

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.G_inter_nonempty {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    (S ∩ U.carrier).Nonempty := by sorry
