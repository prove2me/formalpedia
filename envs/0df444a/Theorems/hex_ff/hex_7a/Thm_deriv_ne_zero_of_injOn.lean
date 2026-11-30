-- Prove2me | Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
-- name    : deriv_ne_zero_of_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:59:36.21699+00:00
-- url     : https://prove2.me/theorems/ff7ac54f-47b2-4cb8-8db0-c004689a0142
-- title:
--   deriv ne zero of inj On: deriv ne zero of inj On
-- statement:
--   **Injective holomorphic functions have nonzero derivative.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1034-L1160
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1034-L1160

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {a : ℂ} (ha : a ∈ U) :
    deriv f a ≠ 0 := by sorry
