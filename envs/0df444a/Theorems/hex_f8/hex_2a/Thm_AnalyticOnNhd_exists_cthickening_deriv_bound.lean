-- Prove2me | Theorems.hex_f8.hex_2a.Thm_AnalyticOnNhd_exists_cthickening_deriv_bound
-- name    : AnalyticOnNhd.exists_cthickening_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:34.072313+00:00
-- url     : https://prove2.me/theorems/f82a20c5-fac7-4290-b99a-6b0d4c8d2379
-- title:
--   Analytic On Nhd: exists cthickening deriv bound
-- statement:
--   The derivative of a holomorphic function is uniformly bounded on a sufficiently small
--   closed thickening of any compact subset of its open domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ParametricIntegral.lean#L45-L60
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ParametricIntegral.lean#L45-L60

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory Set
open scoped Topology

theorem AnalyticOnNhd.exists_cthickening_deriv_bound
    {Ω K : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (hΩopen : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆ Ω ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Metric.cthickening δ K, ‖deriv f w‖ ≤ C := by sorry
