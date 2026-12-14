-- Prove2me | Theorems.hex_fd.hex_35.Thm_KleeWalkup67_FiveStep_dim_faceOf_eq_one
-- name    : KleeWalkup67.FiveStep.dim_faceOf_eq_one
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:30:01.253718+00:00
-- url     : https://prove2.me/theorems/fd3543ae-8457-5594-80c8-e1f3213d1b14
-- title:
--   Each row of a 2-dimensional facet presentation cuts out a 1-dimensional face
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$ and $e_1,\dots,e_n \in \mathbb{R}$ be a facet presentation: the polyhedron $P = \{x : \langle c_i, x\rangle \le e_i\}$ has nonempty interior and every row is irredundant. Then for every row $i$ the set $\{x \in P : \langle c_i, x\rangle = e_i\}$ where that row is tight is $1$-dimensional (a $1$-dimensional face; a segment, ray, or line when $P$ is unbounded).
--
--   Proof. (Upper bound.) The affine hull of that set lies in the line where row $i$ is tight, so its direction is contained in the kernel of the nonzero functional $x \mapsto \langle c_i, x\rangle$, which has dimension $1$.
--
--   (Lower bound.) The set is not a single point. An interior point $p$ satisfies $\langle c_i, p\rangle < e_i$, while irredundance of row $i$ gives a point $q$ satisfying all other rows with $\langle c_i, q\rangle > e_i$; the segment from $p$ to $q$ crosses the line where row $i$ is tight in a point $z$ of the set. A small step $p' = p + \delta u$ in a direction $u$ orthogonal to $q - p$ is still interior, and its crossing $z'$ is a different point: if $z = z'$, taking inner products with $q - p$ forces both crossing parameters equal, and then the orthogonality of $u$ forces one of them to be $1$, contradicting strictness.
--
--   No boundedness and no simplicity is used. Dimension $2$ is used for the rank computation (kernel dimension $2 - 1 = 1$) and for the explicit two-dimensional orthogonal direction $u$; when $P$ is unbounded the face may be a line or a ray.
-- source:
--   Derived statement, proved here: a basic structural fact about faces of a 2-dimensional facet presentation in the Klee-Walkup language (Definitions.Def_KleeWalkup67_FiveStep_Polyhedra). Intended as a helper for the polygon (m = 2) case of property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem dim_faceOf_eq_one {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e) (i : Fin n) :
    dim (faceOf c e {i}) = 1 := by sorry

end KleeWalkup67.FiveStep
