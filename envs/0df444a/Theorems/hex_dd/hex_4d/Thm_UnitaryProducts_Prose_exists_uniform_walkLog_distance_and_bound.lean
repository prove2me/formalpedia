-- Prove2me | Theorems.hex_dd.hex_4d.Thm_UnitaryProducts_Prose_exists_uniform_walkLog_distance_and_bound
-- name    : UnitaryProducts.Prose.exists_uniform_walkLog_distance_and_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:14.695174+00:00
-- url     : https://prove2.me/theorems/dd4d712f-a49d-5d0d-a2d4-d07c086b7716
-- title:
--   Prose: exists uniform walk Log distance and bound
-- statement:
--   Lemma A.2(ii), after (log-integral): on one closed relative neighborhood,
--   the rotated spectrum is uniformly separated from the cut and the resolvents are
--   uniformly bounded. Compactness supplies the positive distance without changing constants.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L50-L109
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L50-L109

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
open UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.exists_uniform_walkLog_distance_and_bound (a : ℝ → ℝ) (w : ℝ)
    (W : ℝ → 𝕄) (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hW : ContinuousOn W (Icc (0 : ℝ) 1)) (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ x ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (x : ℂ)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∃ ε > 0, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ δ →
      (∀ z ∈ spectrum ℂ (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s),
        ∀ x : ℝ, x ≤ 0 → ε ≤ ‖z - (x : ℂ)‖) ∧
      (spectrum ℂ (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) ⊆
        Complex.slitPlane) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        ‖walkLogResolvent (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) u‖ ≤ C := by sorry
