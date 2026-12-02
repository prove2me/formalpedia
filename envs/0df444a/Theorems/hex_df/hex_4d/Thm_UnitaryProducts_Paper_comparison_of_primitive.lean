-- Prove2me | Theorems.hex_df.hex_4d.Thm_UnitaryProducts_Paper_comparison_of_primitive
-- name    : UnitaryProducts.Paper.comparison_of_primitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:47.616992+00:00
-- url     : https://prove2.me/theorems/df4d98b3-483c-55e0-a37f-b92bcc926dd0
-- title:
--   Paper: comparison of primitive
-- statement:
--   The Burgarth specialization of Theorem 2.2: a primitive of `K - G`
--   leaves only the commutator integral. Countably many derivative exceptions are allowed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L272-L290
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L272-L290

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.comparison_of_primitive {a b : ℝ} (hab : a ≤ b) (K G U V Y : ℝ → 𝕄)
    (S : Set ℝ) (hS : S.Countable)
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hYc : ContinuousOn Y (Icc a b)) (hYa : Y a = 0)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Y (K t - G t) t) :
    star (U b) * (1 - I • Y b) * V b - 1 =
      ∫ t in a..b, star (U t) * (K t * Y t - Y t * G t) * V t := by sorry
