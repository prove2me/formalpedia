-- Prove2me | Theorems.hex_fa.hex_75.Thm_SubdetDiameter_Gauss_cone_second_moment
-- name    : SubdetDiameter.Gauss.cone_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:55.790352+00:00
-- url     : https://prove2.me/theorems/fa75954a-e8ca-568a-a826-c601f4417d1c
-- title:
--   Second moment of a standard Gaussian restricted to a cone
-- statement:
--   Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. Let $C\subseteq\mathbb R^n$ be a measurable cone, i.e. $tx\in C$ whenever $x\in C$ and $t>0$. Then
--
--   $$\int_C\|x\|^2\,d\gamma_n(x)\ \le\ n\,\gamma_n(C).$$
--
--   (In fact equality holds, since the radius and the direction of a Gaussian vector are independent.) The inequality follows from the scale invariance $\gamma_n(C)=\int_C t^n\varphi(tx)\,dx$ for $t\in(0,1)$ and $e^s\ge 1+s$. It is the Gaussian counterpart of the relation $\mathrm{vol}(S)=B(S)/n$ of Eq. (3) of the source.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 5, Eq. (3) (basic integration for spherical cones), Gaussian form

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem cone_second_moment (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (hC : MeasurableSet C) (hcone : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) :
    ∫⁻ x in C, ‖x‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (n : ENNReal) * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by sorry

end SubdetDiameter.Gauss
