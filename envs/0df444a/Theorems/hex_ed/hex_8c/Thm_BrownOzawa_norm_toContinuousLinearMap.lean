-- Prove2me | Theorems.hex_ed.hex_8c.Thm_BrownOzawa_norm_toContinuousLinearMap
-- name    : BrownOzawa.norm_toContinuousLinearMap
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:00:06.459013+00:00
-- url     : https://prove2.me/theorems/ed8c0d0e-3aee-5360-bbfa-98c980b68af6
-- title:
--   Theorem 1.5.3 — the norm of a completely positive map is $\|\varphi\|=\|\varphi(1)\|$
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H$ a complex Hilbert space and $\varphi\colon A\to\mathbb B(H)$ a completely positive map. Then $\varphi$ is bounded and its operator norm is attained at the unit:
--   $$\|\varphi\|=\|\varphi(1)\|.$$
--
--   This is the “in particular” part of Stinespring's theorem. It shows for instance that a completely positive map is contractive exactly when $\|\varphi(1)\|\le1$.
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. $\|\varphi\|$ is the operator norm of `toContinuousLinearMap φ`, which is $\varphi$ viewed as a continuous linear map $A\to\mathbb B(H)$. The case $A=0$ is included (both sides vanish).
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Theorem 1.5.3 (“In particular, ‖φ‖ = ‖V*V‖ = ‖φ(1)‖”), p. 10. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Mathlib

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open Complex ContinuousLinearMap UniformSpace Completion

noncomputable section

section
open BrownOzawa

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (φ : A →CP (H →L[ℂ] H))

section
open BrownOzawa.PreStinespring

variable {φ}

end

section
open BrownOzawa.PreStinespring

variable {φ}

end

open PreStinespring

theorem BrownOzawa.norm_toContinuousLinearMap : ‖toContinuousLinearMap φ‖ = ‖φ 1‖ := by sorry
