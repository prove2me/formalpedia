-- Prove2me | Theorems.hex_fb.hex_10.Thm_SYK_GaussianChaos_partialList_eq_partialMulti
-- name    : SYK.GaussianChaos.partialList_eq_partialMulti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:01.397736+00:00
-- url     : https://prove2.me/theorems/fb105183-eb9d-5292-a3ab-5fe49c529f5c
-- title:
--   Gaussian Chaos: partial List eq partial Multi
-- statement:
--   An ordered derivative list represents the multi-index given by its multiplicities.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L671-L675
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L671-L675

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.partialList_eq_partialMulti (l : List ι)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ l.length f) :
    partialList l f = partialMulti (fun i => l.count i) f := by sorry
