-- Prove2me | Theorems.hex_e9.hex_85.Thm_Erdos910_Rudin_Plane_cross_of_seg
-- name    : Erdos910.Rudin.Plane.cross_of_seg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:09.080681+00:00
-- url     : https://prove2.me/theorems/e98500cd-b581-5b39-92ce-14b6518d0d4e
-- title:
--   A crossing from a segment
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $P = I \cap O_P$ and $P'$ be disjoint, and suppose every section meeting $S$ meets $P'$. If a horizontal segment of $Y$ at height $t$ inside $U$ joins a point of $S$ to a point of $P$, then some horizontal segment of $Y$ inside $U$ joins a point of $P$ to a point of $P'$ (`Cross`).
--
--   _Role:_ used in Case 2(ii).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L207-L275

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.cross_of_seg {S P P' OP : Set E} (hOP : IsOpen OP) (hP : P = Q.I ∩ OP)
    (hPP' : Disjoint P P')
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty → (P' ∩ R.carrier).Nonempty)
    (U Y : Section Q) {t xs xp : ℝ} (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1))
    (hxp : xp ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hp : (stage Y.k).φ (xp, t) ∈ P) (hseg : ∀ x ∈ uIcc xs xp, (stage Y.k).φ (x, t) ∈ U.carrier) :
    Cross Y U P P' := by sorry
