-- Prove2me | Theorems.hex_ee.hex_0e.Thm_UnitaryProducts_Prose_regulated_real_coefficient
-- name    : UnitaryProducts.Prose.regulated_real_coefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:38:25.414293+00:00
-- url     : https://prove2.me/theorems/ee0e93ac-931b-5f63-a0b7-7c4fdf911255
-- title:
--   Prose: regulated real coefficient
-- statement:
--   Section 2, existence paragraph after Theorem 2.2: the real linear coefficient
--   `X ↦ -i G(t) X`, as a continuous linear operator, has the required one-sided limits.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L87-L99
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L87-L99

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.regulated_real_coefficient {G : ℝ → 𝕄} {a b : ℝ} (hG : Regulated G a b) :
    let A := fun t ↦ ContinuousLinearMap.mul ℝ 𝕄 (-I • G t)
    (∀ t ∈ Ico a b, ∃ L : 𝕄 →L[ℝ] 𝕄, Tendsto A (𝓝[>] t) (𝓝 L)) ∧
    (∀ t ∈ Ioc a b, ∃ L : 𝕄 →L[ℝ] 𝕄, Tendsto A (𝓝[<] t) (𝓝 L)) := by sorry
