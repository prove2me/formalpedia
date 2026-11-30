-- Prove2me | Theorems.hex_f3.hex_37.Thm_GaussianLSI_condEnt_sq_le_partial_deriv_sq
-- name    : GaussianLSI.condEnt_sq_le_partial_deriv_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:59.874214+00:00
-- url     : https://prove2.me/theorems/f337e8d7-809b-5d5a-897a-3e1f7b9a0749
-- title:
--   Gaussian LSI: cond Ent sq le partial deriv sq
-- statement:
--   Conditional entropy of `g²` bounded by `2∫(∂ᵢg)²` via one-dimensional LSI.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L197-L244
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L197-L244

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI

theorem GaussianLSI.condEnt_sq_le_partial_deriv_sq {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : ∀ i, Continuous (fun x => partialDeriv i g x))
    (x : Fin n → ℝ)
    (hslice : GaussianSobolevReal.MemW12GaussianReal (sliceFunction i g x) (gaussianReal 0 1)) :
    SubAddEnt.condEntExceptCoord (μs := fun _ : Fin n => gaussianReal 0 1) i
        (fun z => (g z)^2) x ≤
      2 * ∫ y, (partialDeriv i g (Function.update x i y))^2 ∂(gaussianReal 0 1) := by sorry
