-- Prove2me | Theorems.hex_fe.hex_43.Thm_SubdetDiameter_Gauss_tight_basis
-- name    : SubdetDiameter.Gauss.tight_basis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:55.307764+00:00
-- url     : https://prove2.me/theorems/fe43b8f8-89c9-52a6-af47-aa3adb2d1235
-- title:
--   Every vertex of $\{Ax\le b\}$ has $n$ tight rows forming a non-singular submatrix
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. If $v$ is a vertex (extreme point) of $P$, then there are indices $r_1,\dots,r_n$ such that every inequality $\langle a_{r_k},v\rangle\le b_{r_k}$ is tight at $v$ and the $n\times n$ integer matrix with rows $a_{r_1},\dots,a_{r_n}$ is non-singular:
--
--   $$\langle a_{r_k}, v\rangle = b_{r_k}\ (k=1,\dots,n),\qquad \det\big(A_{r_k,j}\big)_{k,j=1}^n\neq 0.$$
--
--   This is the standard characterization of vertices of a polyhedron used in the introduction of the source: a vertex is a point of $P$ at which $n$ linearly independent inequalities are tight. It provides the simplicial cone of tight rows inside the normal cone of $v$.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 1 (definition of vertex) and p. 4 (simplex spanned by the tight rows)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem tight_basis {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)) :
    ∃ r : Fin n → Fin m, (∀ k, ⟪SubdetDiameter.Polytope.rowVec A (r k), v⟫ = b (r k)) ∧
      (A.submatrix r id).det ≠ 0 := by sorry

end SubdetDiameter.Gauss
