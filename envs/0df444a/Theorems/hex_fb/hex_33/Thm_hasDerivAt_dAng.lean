-- Prove2me | Theorems.hex_fb.hex_33.Thm_hasDerivAt_dAng
-- name    : hasDerivAt_dAng
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:02.113249+00:00
-- url     : https://prove2.me/theorems/fb33d330-e671-52af-8a12-1c1f835068bc
-- title:
--   has Deriv At d Ang: has Deriv At d Ang
-- statement:
--   `r ↦ C_θ` has derivative `Re(∂_r∂_θγ) X + Im(∂_r∂_θγ) Y`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L376-L393
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L376-L393

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem hasDerivAt_dAng (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (θ : ℝ) : HasDerivAt (fun s => dAng G s θ) (dMix G r θ) r := by sorry
