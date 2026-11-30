-- Prove2me | Theorems.hex_df.hex_6f.Thm_uniform_in_snd
-- name    : uniform_in_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:24:29.490772+00:00
-- url     : https://prove2.me/theorems/df6fe1cf-cc9a-525d-be4c-aa097553f7bc
-- title:
--   uniform in snd: uniform in snd
-- statement:
--   Uniform continuity in the first variable, uniformly in the second, on a compact
--   rectangle.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1461-L1470
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1461-L1470

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem uniform_in_snd {E : Type*} [PseudoMetricSpace E] {f : ℝ → ℝ → E} {b T : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 b ×ˢ Icc 0 T)) {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Icc 0 b, |s - r₀| < η → ∀ θ ∈ Icc 0 T, dist (f s θ) (f r₀ θ) < ε := by sorry
