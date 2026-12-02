-- Prove2me | Theorems.hex_e7.hex_3c.Thm_UnitaryProducts_Paper_walk_band_log
-- name    : UnitaryProducts.Paper.walk_band_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:35.917161+00:00
-- url     : https://prove2.me/theorems/e73cd405-32f0-5fc8-8a5f-520b5298b55a
-- title:
--   Paper: walk band log
-- statement:
--   The walk paragraph in §4.3: a band of a walk on moving arcs with spectral gap
--   at least `g ≥ ϑ` puts the spectrum in a closed arc of length `2π - ϑ`, whose complementary
--   open arc contains no eigenvalue. Every Hermitian logarithm with spectrum in
--   the complementary closed arc $[a, a + 2\pi - \vartheta]$ (in particular the $\Lambda$ of Lemma A.2
--   and the walk comparison) has the walk's band as its band in $[\alpha, \beta]$, with gap at least
--   `g`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L192-L256
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L192-L256

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.walk_band_log [NeZero d] (W : ℝ → 𝕄) (α β g : ℝ → ℝ) (ϑ : ℝ)
    (hW : (walk W 1).1) (hWc : ContinuousOn W (Icc (0 : ℝ) 1))
    (hband : trackedCircularBand W α β g) (hϑ : 0 < ϑ)
    (hϑg : ∀ s ∈ Icc (0 : ℝ) 1, ϑ ≤ g s) :
    ∃ a : ℝ → ℝ, spectrumAvoidsOpenArc W ϑ a ∧
      ∀ (Λ : ℝ → 𝕄) (hΛ : ∀ s ∈ Icc (0 : ℝ) 1, (Λ s).IsHermitian),
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), UnitaryProducts.evol (Λ s) 1 = W s ∧
          ∀ i, (hΛ s hs).eigenvalues i ∈ Icc (a s) (a s+(2*π-ϑ))) →
        ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
          α s ∉ spectrum ℝ (Λ s) ∧ β s ∉ spectrum ℝ (Λ s) ∧
          (∀ i j, (hΛ s hs).eigenvalues i ∈ Icc (α s) (β s) →
            (hΛ s hs).eigenvalues j ∉ Icc (α s) (β s) →
            g s ≤ |(hΛ s hs).eigenvalues i-(hΛ s hs).eigenvalues j|) ∧
          (∀ i, (hΛ s hs).eigenvalues i ∈ Icc (α s) (β s) ↔
            ∃ θ ∈ Ioo (α s) (β s), Complex.exp (-I*(θ:ℂ)) =
              Complex.exp (-I*((hΛ s hs).eigenvalues i:ℂ))) := by sorry
