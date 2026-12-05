-- Prove2me | Theorems.hex_e9.hex_bb.Thm_WeilConjectures_Homological_ShiftStep_Compat_associator
-- name    : WeilConjectures.Homological.ShiftStep.Compat.associator
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:59:57.051764+00:00
-- url     : https://prove2.me/theorems/e9bb5029-5dfc-55ad-9444-fccf086ecabd
-- title:
--   The associator is compatible with composite steps
-- statement:
--   For steps $\sigma$, $\sigma'$, $\sigma''$ of $\Phi$, $\Psi$, $\Theta$, the associator $(\Phi\Psi)\Theta\cong\Phi(\Psi\Theta)$ is compatible with $(\sigma\sigma')\sigma''$ and $\sigma(\sigma'\sigma'')$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
open CategoryTheory
variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]

theorem WeilConjectures.Homological.ShiftStep.Compat.associator {Φ : 𝒞 ⥤ 𝒟} {Ψ : 𝒟 ⥤ ℰ} {Θ : ℰ ⥤ ℱ} (σ : ShiftStep Φ) (σ' : ShiftStep Ψ) (σ'' : ShiftStep Θ) :
    Compat ((σ.comp σ').comp σ'') (σ.comp (σ'.comp σ'')) (Functor.associator Φ Ψ Θ).hom := by sorry
