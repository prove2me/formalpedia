-- Prove2me | Theorems.hex_e1.hex_b1.Thm_TranslationIntegration_certifiedSimpleToClassified_injective
-- name    : TranslationIntegration.certifiedSimpleToClassified_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T23:04:49.589884+00:00
-- url     : https://prove2.me/theorems/e1b1444f-4e7a-46fa-b339-f7fbcbde89ed
-- title:
--   Translation Integration: certified Simple To Classified injective
-- statement:
--   The Translation Integration construction uses the certified Simple To Classified injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L2843-L2855
-- source:
--   https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L2843-L2855

module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Int.Star
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Definitions.hex_97.hex_d3.Def_BirthdayNonbacktracking_Solution
set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
open TranslationIntegration
open TranslationReversal
noncomputable section
variable {V : Type*} [Fintype V]
variable {d : ℕ} [NeZero d]
variable (G : SimpleGraph V) (hG : IsRegularOfDegree G d)
attribute [local instance] TranslationIntegration.graphAdjDecidable
attribute [local instance] TranslationIntegration.vertexDecidableEq

theorem TranslationIntegration.certifiedSimpleToClassified_injective
    {start : OrientedEdge G} {k L : ℕ} :
    Function.Injective
      (certifiedSimpleToClassified (d := d) G hG :
        CertifiedEligibleSimpleReturn (d := d) G hG start k L →
          CertifiedClassifiedReturn (d := d) G hG start k L) := by sorry
