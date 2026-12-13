-- Prove2me | Theorems.hex_fb.hex_92.Thm_Erdos910_Rudin_Plane_GB_mono
-- name    : Erdos910.Rudin.Plane.GB.mono
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:33.88392+00:00
-- url     : https://prove2.me/theorems/fb927b24-12c1-5ef1-a717-0bae0ac19266
-- title:
--   Shrinking the heights keeps a box in G(S)
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. Let $S$ be closed and the box $(a, b) \times C$ be in $G(S)$. If $C' \subseteq C$ is relatively open in $H_U$, then the box $(a, b) \times C'$ is in $G(S)$.
--
--   _Role:_ monotonicity of $G(S)$ for boxes.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean#L86-L128

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.GB.mono {S : Set E} {β : Box} (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β)
    {C' : Set ℝ} (hC' : RelOpen U C') (hCC : C' ⊆ β.C) : GB U S ⟨β.a, β.b, C'⟩ := by sorry
