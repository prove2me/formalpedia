-- Prove2me | Theorems.hex_dd.hex_2b.Thm_Erdos910_Rudin_Plane_bad_interior
-- name    : Erdos910.Rudin.Plane.bad_interior
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:49.499929+00:00
-- url     : https://prove2.me/theorems/dd2b5d24-bebc-56d3-9fe3-670fd46f22d5
-- title:
--   Where the special points lie
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. For every $k$ and $r \in \mathbb{Z}/3$, the special point $\mathrm{pt}\,r$ lies in the interior of the first link, the middle link $L_m$ or the last link of $\Gamma_k$.
--
--   _Role:_ locates $a, b, c$ in every chain.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/GNonempty.lean#L73-L83

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Fin.CommRing

theorem Erdos910.Rudin.Plane.bad_interior (k : ℕ) (r : Fin 3) :
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link 0) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link (stage k).m) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link ((stage k).L - 1)) := by sorry
