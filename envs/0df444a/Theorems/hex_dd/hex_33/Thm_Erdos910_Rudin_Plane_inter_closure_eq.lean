-- Prove2me | Theorems.hex_dd.hex_33.Thm_Erdos910_Rudin_Plane_inter_closure_eq
-- name    : Erdos910.Rudin.Plane.inter_closure_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:59.194656+00:00
-- url     : https://prove2.me/theorems/dd33f347-7a7f-5f90-b047-afa2b1c05cdc
-- title:
--   S meets the closure of a section in G(S) only inside it
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). If $U \in G(S)$, then
--   $$S \cap \overline U = S \cap U.$$
--
--   _Role:_ a consequence of $S$ missing the ends.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Sections.lean#L50-L60

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.inter_closure_eq {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    S ∩ closure U.carrier = S ∩ U.carrier := by sorry
