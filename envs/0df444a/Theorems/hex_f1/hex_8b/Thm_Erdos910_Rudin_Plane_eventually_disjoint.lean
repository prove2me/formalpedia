-- Prove2me | Theorems.hex_f1.hex_8b.Thm_Erdos910_Rudin_Plane_eventually_disjoint
-- name    : Erdos910.Rudin.Plane.eventually_disjoint
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:12.083633+00:00
-- url     : https://prove2.me/theorems/f18b0424-8b73-5979-b730-36199753decf
-- title:
--   Small links eventually miss a closed set
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Let $F$ be closed and $z \notin F$. Then there is $n_0$ such that for all $t \ge n_0$ every link of stage $t$ containing $z$ is disjoint from $F$.
--
--   _Role:_ the links shrink to points (diameter less than $1/(t+1)$).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L214-L230

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.eventually_disjoint {F : Set E} (hF : IsClosed F) {z : E} (hz : z ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → ∀ i < (stage t).L, z ∈ (stage t).φ '' slink i →
      Disjoint ((stage t).φ '' slink i) F := by sorry
