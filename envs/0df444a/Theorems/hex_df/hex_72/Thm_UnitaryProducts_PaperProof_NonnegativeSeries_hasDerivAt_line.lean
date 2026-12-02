-- Prove2me | Theorems.hex_df.hex_72.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivAt_line
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivAt_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:17.063159+00:00
-- url     : https://prove2.me/theorems/df723b5b-9307-5340-9329-65d77a680650
-- title:
--   Nonnegative Series: has Deriv At line
-- statement:
--   Differentiate the algebra series in an arbitrary, possibly noncommuting direction.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L183-L216
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L183-L216

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivAt_line {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {a b : A} (ha : ‖a‖ < 2 * π) :
    HasDerivAt (fun z : ℂ ↦ algebraSeries c (a + z • b))
      (∑' n, (c n : ℂ) • cubicPowDerivative a b n) 0 := by sorry
