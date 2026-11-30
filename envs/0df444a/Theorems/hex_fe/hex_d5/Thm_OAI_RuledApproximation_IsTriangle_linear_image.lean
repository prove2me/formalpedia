-- Prove2me | Theorems.hex_fe.hex_d5.Thm_OAI_RuledApproximation_IsTriangle_linear_image
-- name    : OAI.RuledApproximation.IsTriangle.linear_image
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T07:23:25.308814+00:00
-- url     : https://prove2.me/theorems/fed5e4b2-f769-4960-bf76-97b8250546eb
-- title:
--   Injective linear images of non-degenerate triangles are triangles
-- statement:
--   Let $E$ and $F$ be real vector spaces (of arbitrary dimension; no norm or topology is involved). A subset $P\subseteq E$ is called a **triangle** if there are a point $c\in E$ and two linearly independent vectors $u,v\in E$ such that
--
--   $$
--   P=\{\,c+s\,u+t\,v \;:\; s\ge 0,\ t\ge 0,\ s+t\le 1\,\},
--   $$
--
--   that is, $P$ is the solid, non-degenerate triangle with vertices $c$, $c+u$ and $c+v$.
--
--   **Theorem.** If $P\subseteq E$ is a triangle and $f\colon E\to F$ is an injective linear map, then the image $f(P)$ is a triangle in $F$. Explicitly, if $P$ is given by $c,u,v$ as above, then
--
--   $$
--   f(P)=\{\,f(c)+s\,f(u)+t\,f(v) \;:\; s\ge 0,\ t\ge 0,\ s+t\le 1\,\},
--   $$
--
--   and $f(u)$, $f(v)$ are again linearly independent.
--
--   In the cylinder-covering problems of this development, the base of a cylinder is a planar set lying in the plane orthogonal to the cylinder's axis, and a "triangle cylinder" is one whose base is a triangle in this sense. The lemma lets triangular bases be moved along injective linear maps, for example from a reference triangle in $\mathbb{R}^2$ into the orthogonal plane of an axis, or by a rotation of space, without losing the triangle shape; it is used to certify the two triangular tip cylinders in the singular tetrahedron cover.
--
--   **Formalization Note** The predicate is `IsTriangle`, and linear independence of the pair is stated as `LinearIndependent ℝ ![u, v]`. Only injectivity of the `ℝ`-linear map `f` is assumed; surjectivity is not needed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/RuledCovering/TipCylinders.lean#L12-L26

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
import Definitions.hex_c6.hex_c7.Def_OAI_Geometry_RuledCovering_CapAsymptotics
import Definitions.hex_ba.hex_7d.Def_OAI_Geometry_RuledCovering_SingularEnergy
import Definitions.hex_ab.hex_07.Def_OAI_Geometry_RuledCovering_EnergyIntegral
import Definitions.hex_36.hex_86.Def_OAI_Geometry_RuledCovering_TipCylinders

open OAI OAI.RuledApproximation
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

theorem OAI.RuledApproximation.IsTriangle.linear_image {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {P : Set E} (hP : IsTriangle P) (f : E →ₗ[ℝ] F) (hf : Function.Injective f) :
    IsTriangle (f '' P) := by sorry
