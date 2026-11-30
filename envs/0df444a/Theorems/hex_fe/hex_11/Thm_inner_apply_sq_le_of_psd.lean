-- Prove2me | Theorems.hex_fe.hex_11.Thm_inner_apply_sq_le_of_psd
-- name    : inner_apply_sq_le_of_psd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:19.757067+00:00
-- url     : https://prove2.me/theorems/fe1143dd-6e4a-46ac-a0ec-eee5148d37c6
-- title:
--   inner apply sq le of psd: inner apply sq le of psd
-- statement:
--   Cauchy–Schwarz for a positive semidefinite symmetric operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8637-L8650
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8637-L8650

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem inner_apply_sq_le_of_psd {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hp : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x y : H) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by sorry
