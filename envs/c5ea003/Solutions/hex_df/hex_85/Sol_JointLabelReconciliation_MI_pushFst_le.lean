-- Prove2me | solution 1 for JointLabelReconciliation.MI_pushFst_le
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T05:33:48.735627+00:00
-- url     : https://prove2.me/submissions/c6cf907e-345c-40b0-88e0-7886075accf8

-- Sol generated from Applications/JointLabelReconciliation.lean
import Mathlib
import Definitions.hex_04.hex_27.Def_Applications_ChainedLabelWidth
import Definitions.hex_a6.hex_d5.Def_Applications_JointLabelReconciliation
import Definitions.hex_0a.hex_7a.Def_Applications_LabelEntropyDeficit
import Theorems.hex_fa.hex_57.Thm_JointLabelReconciliation_H_joint_sub
import Theorems.hex_95.hex_44.Thm_JointLabelReconciliation_H_sub_H_push
import Theorems.hex_fb.hex_4b.Thm_JointLabelReconciliation_marg1_pushFst
import Theorems.hex_9c.hex_a9.Thm_JointLabelReconciliation_marg2_pushFst
import Theorems.hex_1a.hex_ca.Thm_LabelEntropy_D_superadditive
/-
# The joint-label reconciliation: encoding-invariance and one-sided artifacts

## Context (FACT round-29 #2, verdict "THE-ORIGINAL-STANDS")

Two runs on an *identical* population disagreed about the joint channel:
a width-valid chained encoding reported `36` labels and a large mutual
information, a rebuild using a too-narrow decimal frame reported `18` labels
and a much smaller mutual information.  Which reading is the artifact?

This file answers the question *structurally*, i.e. without access to either
run's data:

* `MI_pushFst_eq_of_injective` — **encoding invariance**: any two width-valid
  (injective) label encodings of the same population give the *same* mutual
  information.  Two clean re-implementations therefore *must* agree; agreement
  is evidence of correctness, and paper 91's value is reproduced by the clean
  cross-check for this reason.
* `MI_pushFst_le` — **one-sidedness (data-processing inequality)**: a
  non-injective label encoding can only *lower* the measured mutual
  information.  Collision artifacts are therefore *signed*: the discrepant
  reading is always the smaller one, so the larger of two readings on the same
  population is the admissible one.
* `narrow_frame_strictly_loses` — on the audited `4 × 9` population the narrow
  `·3` frame strictly loses label entropy, quantitatively:
  `H(narrow labels) ≤ log₂ 36 - 1/18`.

Together: a disagreement between a width-valid and a width-invalid chaining can
only be resolved *in favour of the width-valid one*.  This is the formal content
of the verdict.

The entropy toolkit lives in `Applications.LabelEntropyDeficit`, the arithmetic
of chained frames in `Applications.ChainedLabelWidth`.
-/

open JointLabelReconciliation

open Finset LabelEntropy

variable {α β α' : Type*} [Fintype α] [Fintype β] [Fintype α'] [DecidableEq α']








/-! ## Entropy loss of a labelling equals the total fiber deficit -/





/-! ## Marginals of a coarsened joint weight -/




/-! ## The two structural theorems -/




/-! ## Strictness on the audited `4 × 9` population -/
















open JointLabelReconciliation in
theorem solution{f : α → α'} {p : α × β → ℝ} (hp : ∀ q, 0 ≤ p q) :
    MI (pushFst f p) ≤ MI p := by
  have hmarg1 : H univ (marg1 (pushFst f p)) = H univ (push f (marg1 p)) := by
    rw [marg1_pushFst]
  have hmarg2 : H univ (marg2 (pushFst f p)) = H univ (marg2 p) := by
    rw [marg2_pushFst]
  have hjoint := H_joint_sub f p
  have hfirst := H_sub_H_push f (marg1 p)
  -- per-fiber concavity: the sliced deficits never exceed the marginal deficit
  have hkey : ∀ u : α', ∑ y : β, D (fib f u) (fun x => p (x, y))
      ≤ D (fib f u) (marg1 p) := by
    intro u
    have := D_superadditive (s := fib f u) (t := (univ : Finset β))
      (v := fun y x => p (x, y)) (fun y _ x _ => hp (x, y))
    simpa [marg1] using this
  have hsum : ∑ u : α', ∑ y : β, D (fib f u) (fun x => p (x, y))
      ≤ ∑ u : α', D (fib f u) (marg1 p) :=
    Finset.sum_le_sum fun u _ => hkey u
  simp only [MI, hmarg1, hmarg2]
  linarith
