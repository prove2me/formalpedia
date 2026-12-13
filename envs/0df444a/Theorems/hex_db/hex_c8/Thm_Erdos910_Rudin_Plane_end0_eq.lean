-- Prove2me | Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
-- name    : Erdos910.Rudin.Plane.end0_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:28.410642+00:00
-- url     : https://prove2.me/theorems/dbc899ad-1148-5bc7-9c74-f7dc4942b97b
-- title:
--   The left end of a section
-- statement:
--   A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Then the end of $U$ towards $L_{i-1}$ is
--   $$\varphi_k\big(\{i\} \times H_U\big).$$
--
--   _Role:_ coordinate description of the ends.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L655-L683

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q)

theorem Erdos910.Rudin.Plane.end0_eq : U.end0 = (stage U.k).φ '' ({(U.i : ℝ)} ×ˢ heights U) := by sorry
