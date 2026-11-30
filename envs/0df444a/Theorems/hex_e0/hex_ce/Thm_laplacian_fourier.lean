-- Prove2me | Theorems.hex_e0.hex_ce.Thm_laplacian_fourier
-- name    : laplacian_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:33.849498+00:00
-- url     : https://prove2.me/theorems/e0ce5332-8ce6-42ad-a5e0-80d1c2140199
-- title:
--   laplacian fourier: laplacian fourier
-- statement:
--   The laplacian fourier construction uses the laplacian fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3895-L3938
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3895-L3938

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem laplacian_fourier {H : ℂ → ℂ} (hHm : AEStronglyMeasurable H)
    (hint : ∀ n : ℕ, n ≤ 2 → Integrable fun ξ => ‖ξ‖ ^ n * ‖H ξ‖) (z : ℂ) :
    Laplacian.laplacian (𝓕 H : ℂ → ℂ) z = 𝓕 (fun ξ => ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * H ξ) z := by sorry
