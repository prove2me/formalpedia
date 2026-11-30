-- Prove2me | Theorems.hex_e8.hex_ba.Thm_V7_Stage1E03_sourcePhaseBReport_shape
-- name    : V7.Stage1E03.sourcePhaseBReport_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:33.800647+00:00
-- url     : https://prove2.me/theorems/e8ba2431-39d1-4efd-ac0f-83ac1f9983d7
-- title:
--   Stage1 E03: source Phase BReport shape
-- statement:
--   The Stage1 E03 construction uses the source Phase BReport shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L221-L335
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L221-L335

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable

theorem V7.Stage1E03.sourcePhaseBReport_shape (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d) :
    let cfg := O3.stage9ExecutionConfig n inst.oracle M U
    let newTrace := (List.range n).map fun j =>
      inst.oracle.observe (O3.ogmgState cfg (j + 1)).current
    let checks := allInterpolationChecks n fun i =>
      inst.oracle.observe (O3.ogmgState cfg i).current
    let terminal := terminalCheck
      (inst.oracle.observe (O3.ogmgState cfg n).current)
      (inst.oracle.observe (O3.ogmgV cfg n))
    let report := sourcePhaseBReport inst eps M n U
    (∃ failed, FailureLedger 2 M report failed ∧
      ((failed.kind = .interpolation ∧ report.trace = newTrace ∧
        report.checkedGuards <+: checks) ∨
       (failed.kind = .terminalDescent ∧
        report.trace = newTrace ++ [inst.oracle.observe (O3.ogmgV cfg n)] ∧
        report.checkedGuards = checks ++ [terminal]))) ∨
    (∃ on, report.outcome = .success on ∧
      on = inst.oracle.observe (O3.ogmgState cfg n).current ∧
      report.trace = newTrace ++ [inst.oracle.observe (O3.ogmgV cfg n)] ∧
      report.checkedGuards = checks ++ [terminal] ∧
      (∀ check ∈ report.checkedGuards, CheckHolds 2 M check) ∧
      lpNorm 2 on.gradient ≤ eps) ∨
    (∃ on, report.outcome = .radius on ∧
      on = inst.oracle.observe (O3.ogmgState cfg n).current ∧
      report.trace = newTrace ++ [inst.oracle.observe (O3.ogmgV cfg n)] ∧
      report.checkedGuards = checks ++ [terminal] ∧
      (∀ check ∈ report.checkedGuards, CheckHolds 2 M check) ∧
      eps < lpNorm 2 on.gradient) := by sorry
