-- Prove2me | Theorems.hex_e3.hex_1c.Thm_OAI_RuledApproximation_coneBand_volume
-- name    : OAI.RuledApproximation.coneBand_volume
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T07:19:56.6272+00:00
-- url     : https://prove2.me/theorems/e31ca90c-35c4-48d2-8f82-dca4b0d96f2f
-- title:
--   The truncated triangle $\{d\le z_1\le a,\ |z_0|\le z_1\}$ has area $a^2-d^2$
-- statement:
--   For real numbers $d$ and $a$ let
--
--   $$
--   B_{d,a}=\{(z_0,z_1)\in\mathbb{R}^2:\ d\le z_1\le a,\ |z_0|\le z_1\}.
--   $$
--
--   If $0\le d\le a$, then the Lebesgue area of $B_{d,a}$ is
--
--   $$
--   |B_{d,a}|=a^2-d^2 .
--   $$
--
--   For $0\le d\le a$ the set $B_{d,a}$ is the trapezoid obtained from the triangle $\{0\le z_1\le a,\ |z_0|\le z_1\}$, of area $a^2$, by removing the part below height $d$. In the singular covering construction it is the reference shape for the base domain of the ruled families, which removes the tip below height $d=c^\gamma$ from the triangle of height $a=\tfrac12$; the formula gives this reference area $\tfrac14-(c^\gamma)^2$.
--
--   **Formalization Note** The area is `volume.real (coneBand d a)`, the real-valued Lebesgue measure on `Plane`. The hypothesis $d\ge0$ matters: for $d<0\le a$ the set is the full triangle, of area $a^2$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/RuledCovering/ConeVolume.lean#L63-L84

import Mathlib
import Definitions.hex_15.hex_6b.Def_RuledCovering
import Definitions.hex_ec.hex_a2.Def_OAI_Geometry_RuledCovering_Projection
import Definitions.hex_fd.hex_6b.Def_OAI_Geometry_RuledCovering_Frames
import Definitions.hex_d9.hex_65.Def_OAI_Geometry_RuledCovering_OuterApproximation
import Definitions.hex_0e.hex_ca.Def_OAI_Geometry_RuledCovering_Lattice
import Definitions.hex_cc.hex_6d.Def_OAI_Geometry_RuledCovering_LocalApproximation
import Definitions.hex_7a.hex_b5.Def_OAI_Geometry_RuledCovering_HyperbolicLattice
import Definitions.hex_3d.hex_28.Def_OAI_Geometry_RuledCovering_HyperbolicCover
import Definitions.hex_f7.hex_04.Def_OAI_Geometry_RuledCovering_Isometries
import Definitions.hex_1a.hex_a2.Def_OAI_Geometry_RuledCovering_Hyperbolic
import Definitions.hex_33.hex_e9.Def_OAI_Geometry_RuledCovering_NilpotentLattice
import Definitions.hex_72.hex_47.Def_OAI_Geometry_RuledCovering_Nilpotent
import Definitions.hex_72.hex_cc.Def_OAI_Geometry_RuledCovering_SingularField
import Definitions.hex_5a.hex_af.Def_OAI_Geometry_RuledCovering_PlanarIntegration
import Definitions.hex_96.hex_e0.Def_OAI_Geometry_RuledCovering_ConeVolume

open OAI OAI.RuledApproximation
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

theorem OAI.RuledApproximation.coneBand_volume {d a : ℝ} (hd : 0 ≤ d) (hda : d ≤ a) :
    volume.real (coneBand d a) = a^2-d^2 := by sorry
