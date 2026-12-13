-- Prove2me | Theorems.hex_ff.hex_09.Thm_Erdos910_Rudin_Plane_exists_lane_link
-- name    : Erdos910.Rudin.Plane.exists_lane_link
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:52.865287+00:00
-- url     : https://prove2.me/theorems/ff097bf8-ce7c-5a0e-8d69-b0b5ebd25630
-- title:
--   The returning lane has a link inside every old link
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Stage $n+1$ sits inside stage $n$ through the step map (`stepMap`, `stepOf`): the new strip is folded once and runs as an outgoing lane over the right run and a returning lane back over both runs, with $N \ge 6$ new links in each old link. For every link $\ell$ of stage $n$, the chain $\Gamma_{n+1}$ has a link $L_A$ in its right run, $m' + 1 \le A < L'$, with
--   $$L_A \subseteq L_\ell \quad\text{and}\quad u + 2k \le A + \ell N + 1,\ \ A + \ell N \le u + 2k,$$
--   that is, $A$ is $u + 2k - \ell N - 1$ or $u + 2k - \ell N$.
--
--   _Role:_ locates the returning lane inside a given link.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/GNonempty.lean#L146-L212

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_lane_link (n ℓ : ℕ) (hℓ : ℓ < (stage n).L) :
    ∃ A, (stage (n + 1)).m + 1 ≤ A ∧ A < (stage (n + 1)).L ∧
      (Q.Γ (n + 1)).link A ⊆ (Q.Γ n).link ℓ ∧
      numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) ≤
        A + ℓ * numN (base planeHomeomorph) (n + 1) + 1 ∧
      A + ℓ * numN (base planeHomeomorph) (n + 1) ≤
        numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) := by sorry
