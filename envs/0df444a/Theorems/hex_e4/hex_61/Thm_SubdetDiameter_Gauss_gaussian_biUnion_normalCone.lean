-- Prove2me | Theorems.hex_e4.hex_61.Thm_SubdetDiameter_Gauss_gaussian_biUnion_normalCone
-- name    : SubdetDiameter.Gauss.gaussian_biUnion_normalCone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:57.174421+00:00
-- url     : https://prove2.me/theorems/e461fdab-4b3a-509e-8c49-d1d48130fba4
-- title:
--   Gaussian measure is additive over normal cones of distinct points
-- statement:
--   For $v\in P$ the normal cone is $N_P(v)=\{c : \langle c, y-v\rangle\le 0 \text{ for all } y\in P\}$, the set of objectives maximized over $P$ at $v$. Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. Let $P\subseteq\mathbb R^n$ be any set and let $J$ be a finite set of points of $P$. Then
--
--   $$\gamma_n\Big(\bigcup_{v\in J}N_P(v)\Big)=\sum_{v\in J}\gamma_n\big(N_P(v)\big).$$
--
--   For distinct $v,w\in P$ the cones $N_P(v)$ and $N_P(w)$ meet only in the hyperplane orthogonal to $v-w$, which is Gaussian-null. This is the Gaussian form of the equality $\sum_{v\in N(I)}\mathrm{vol}(S_v)=\mathrm{vol}(S_{N(I)})$ in Eq. (7) of the source.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 2 and p. 5, Eq. (7)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem gaussian_biUnion_normalCone {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (J : Finset (EuclideanSpace ℝ (Fin n))) (hJ : (J : Set (EuclideanSpace ℝ (Fin n))) ⊆ P) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ J, FirstOrderOpt.ConvexTheory.normalCone P v) =
      ∑ v ∈ J, stdGaussian (EuclideanSpace ℝ (Fin n))
        (FirstOrderOpt.ConvexTheory.normalCone P v) := by sorry

end SubdetDiameter.Gauss
