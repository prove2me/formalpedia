-- Prove2me | Theorems.hex_e4.hex_99.Thm_hasDerivWithinAt_cayley
-- name    : hasDerivWithinAt_cayley
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:42.972991+00:00
-- url     : https://prove2.me/theorems/e4990f2e-5a3b-5196-8824-fb76453d442f
-- title:
--   has Deriv Within At cayley: has Deriv Within At cayley
-- statement:
--   Derivative of the Cayley transform along a positive path `W' = i W A`:
--   `C' = 2 X* A X` with `X = (1 - W)⁻¹`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4672-L4698
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4672-L4698

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}

theorem hasDerivWithinAt_cayley {W A : ℝ → E →L[ℂ] E} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt W (I • (W t * A t)) s t) (hWu : W t ∈ unitary (E →L[ℂ] E))
    (hu : IsUnit (1 - W t)) :
    HasDerivWithinAt (fun τ => cayley (W τ))
      ((2 : ℂ) • (star (Ring.inverse (1 - W t)) * A t * Ring.inverse (1 - W t))) s t := by sorry
