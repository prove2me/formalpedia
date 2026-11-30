-- Prove2me | Theorems.hex_e8.hex_b4.Thm_integral_norm_mul_norm_le
-- name    : integral_norm_mul_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:53.982905+00:00
-- url     : https://prove2.me/theorems/e8b4c11a-5c18-54e0-87ed-b6b03f1ff8ec
-- title:
--   integral norm mul norm le: integral norm mul norm le
-- statement:
--   Cauchy–Schwarz inequality for integrals of norms.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4315-L4324
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4315-L4324

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_norm_mul_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℂ → E} {g : ℂ → F} (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ t, ‖f t‖ * ‖g t‖ ≤ Real.sqrt (∫ t, ‖f t‖ ^ 2) * Real.sqrt (∫ t, ‖g t‖ ^ 2) := by sorry
