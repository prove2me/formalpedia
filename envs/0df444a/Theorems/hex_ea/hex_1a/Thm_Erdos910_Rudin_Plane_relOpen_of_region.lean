-- Prove2me | Theorems.hex_ea.hex_1a.Thm_Erdos910_Rudin_Plane_relOpen_of_region
-- name    : Erdos910.Rudin.Plane.relOpen_of_region
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:10.39434+00:00
-- url     : https://prove2.me/theorems/ea1ac40d-a85e-50a1-b4d0-c4acde856910
-- title:
--   Heights of a relatively open region are relatively open
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $C \subseteq H_U$, $i \le x_1 < x_2 \le j + 1$ and $O$ open with $I \cap O = \varphi_U((x_1, x_2) \times C)$. Then $C$ is relatively open in $H_U$ (`RelOpen`).
--
--   _Role:_ converts openness in $I$ into openness of heights.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean#L35-L56

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.relOpen_of_region {C : Set ℝ} (hCH : C ⊆ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) ≤ x₁) (h12 : x₁ < x₂) (h2 : x₂ ≤ U.j + 1) {O : Set E} (hO : IsOpen O)
    (hR : Q.I ∩ O = (stage U.k).φ '' (Ioo x₁ x₂ ×ˢ C)) : RelOpen U C := by sorry
