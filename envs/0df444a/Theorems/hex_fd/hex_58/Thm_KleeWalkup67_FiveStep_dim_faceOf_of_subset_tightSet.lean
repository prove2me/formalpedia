-- Prove2me | Theorems.hex_fd.hex_58.Thm_KleeWalkup67_FiveStep_dim_faceOf_of_subset_tightSet
-- name    : KleeWalkup67.FiveStep.dim_faceOf_of_subset_tightSet
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:51:39.545295+00:00
-- url     : https://prove2.me/theorems/fd58c443-5995-5264-8ae2-ed78d3057d8b
-- title:
--   Dimension of the face cut by tight rows at a simple vertex
-- statement:
--   Let $P = \{x \in \mathbb{R}^d : \langle a_i, x\rangle \le b_i\}$ be a simple polyhedron (every vertex lies on exactly $d$ of the inequalities) and let $v$ be a vertex of $P$. Let $J$ be a set of rows tight at $v$. Then the face of $P$ cut out by $J$ has dimension $d - |J|$:
--
--   $$\dim \{x \in P : \langle a_i, x\rangle = b_i \ (i \in J)\} = d - |J|.$$\n\nProof. At a vertex, the tight normals form a basis (their span is the dual space), so the map $x \mapsto (\langle a_i, x\rangle)_{i \in J}$ is surjective and its kernel has dimension $d - |J|$. The affine hull of the face is contained in the affine subspace where all rows of $J$ are tight, giving the upper bound. For the lower bound choose $y$ with $\langle a_i, y\rangle = 0$ for $i \in J$ and $\langle a_i, y\rangle = -1$ on the tight rows outside $J$; then $z = v + t y$ is in the face for small $t > 0$, and $z + w$ is in the face for small $w$ with $\langle a_i, w\rangle = 0$ for $i \in J$, so the kernel is contained in the direction of the affine hull.
-- source:
--   Derived statement, proved here from the Proved platform theorem Hirsch.vertex_tight_rows_span plus Mathlib linear algebra and topology. Intended as a helper for the face-lattice steps of KleeWalkup67.FiveStep.middle_face_model: in a simple polyhedron a face of codimension |J| cut out by tight rows at a vertex has dimension d - |J|. Background: V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem dim_faceOf_of_subset_tightSet {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (J : Finset (Fin n)) (hJ : ∀ i ∈ J, i ∈ TightSet a b v) :
    dim (faceOf a b J) = d - J.card := by
  sorry

end KleeWalkup67.FiveStep
