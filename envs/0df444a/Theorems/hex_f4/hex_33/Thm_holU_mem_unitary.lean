-- Prove2me | Theorems.hex_f4.hex_33.Thm_holU_mem_unitary
-- name    : holU_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:00:01.520587+00:00
-- url     : https://prove2.me/theorems/f4337409-0a65-5372-ad5c-62289e13eff0
-- title:
--   hol U mem unitary: hol U mem unitary
-- statement:
--   `V_r`, `H_r` and `U_r` are unitary for `r ∈ [0, 1)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L836-L846
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L836-L846

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}

theorem holU_mem_unitary {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hcirc : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) :
    holV F k r ∈ unitary (L2N →L[ℂ] L2N) ∧ holH F k r ∈ unitary (L2N →L[ℂ] L2N) ∧
      holU F k r ∈ unitary (L2N →L[ℂ] L2N) := by sorry
