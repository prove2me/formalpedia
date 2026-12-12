-- Prove2me | Theorems.hex_ed.hex_81.Thm_MindUploadingTheory_equal_moments_different_threshold
-- name    : MindUploadingTheory.equal_moments_different_threshold
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:17:11.018981+00:00
-- url     : https://prove2.me/theorems/ed81ec21-18e1-54c8-ab4f-330203faa74b
-- title:
--   Matching first two moments need not preserve a nonlinear readout
-- statement:
--   Two explicit laws on four equiprobable outcomes share mean zero and variance one, yet their probabilities of exceeding the threshold one are zero and one quarter. Gaussian conclusions cannot be transferred to arbitrary noise.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
open MeasureTheory
open scoped BigOperators

namespace MindUploadingTheory

theorem equal_moments_different_threshold :
    let x : Fin 4 → ℝ := fun i => if i.val < 2 then -1 else 1
    let y : Fin 4 → ℝ := fun i => if i = 0 then -Real.sqrt 2
      else if i = 3 then Real.sqrt 2 else 0
    (∑ i, x i)/4 = 0 ∧ (∑ i, y i)/4 = 0 ∧
    (∑ i, (x i)^2)/4 = 1 ∧ (∑ i, (y i)^2)/4 = 1 ∧
    (∑ i, if 1 < x i then (1:ℝ) else 0)/4 = 0 ∧
    (∑ i, if 1 < y i then (1:ℝ) else 0)/4 = 1/4 := by sorry

end MindUploadingTheory
