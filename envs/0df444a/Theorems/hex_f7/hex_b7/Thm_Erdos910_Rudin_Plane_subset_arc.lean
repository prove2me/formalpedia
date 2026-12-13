-- Prove2me | Theorems.hex_f7.hex_b7.Thm_Erdos910_Rudin_Plane_subset_arc
-- name    : Erdos910.Rudin.Plane.subset_arc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:15.592561+00:00
-- url     : https://prove2.me/theorems/f7b7a443-5ad3-5623-bb3b-260f5bfbbd47
-- title:
--   A connected subset of a section lies on one horizontal arc
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $W$ be a section, $C \subseteq W$ preconnected, $y \in H_W$ and $x \in [i, j+1]$ with $\varphi_k(x, y) \in C$. Then $C$ lies in the horizontal arc of $W$ at height $y$:
--   $$C \subseteq \varphi_k\big((i, j+1) \times \{y\}\big)$$
--   (`arc W y`).
--
--   _Role:_ sections are locally like a Cantor set times an interval.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Strips.lean#L75-L140

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.subset_arc (W : Section Q) {C : Set E} (hC : IsPreconnected C) (hCW : C ⊆ W.carrier)
    {x y : ℝ} (hy : y ∈ heights W) (hxC : (stage W.k).φ (x, y) ∈ C)
    (hx : x ∈ Icc (W.i : ℝ) (W.j + 1)) : C ⊆ arc W y := by sorry
