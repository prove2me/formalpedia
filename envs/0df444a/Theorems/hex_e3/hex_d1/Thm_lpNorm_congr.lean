-- Prove2me | Theorems.hex_e3.hex_d1.Thm_lpNorm_congr
-- name    : lpNorm_congr
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:06.959164+00:00
-- url     : https://prove2.me/theorems/e3d1d5aa-d8ce-4954-ac6b-1310703f6946
-- title:
--   lp Norm congr
-- statement:
--   The source theorem `lpNorm_congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Analysis.lean#L44-L47

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm



open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

theorem lpNorm_congr {α ε : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α}
    [NormedAddCommGroup ε] {f g : α → ε} (hfg : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by sorry
