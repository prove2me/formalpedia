-- Prove2me | Theorems.hex_fa.hex_ac.Thm_MixedPB_proposition_8_equal_split_violation_after_greedy
-- name    : MixedPB.proposition_8_equal_split_violation_after_greedy
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:02.674481+00:00
-- url     : https://prove2.me/theorems/faac9d7e-f41b-5f13-b429-9451afc280fd
-- title:
--   Proposition 8 — Equal-Split violates EJR1 after Greedy
-- statement:
--   The exact 100-voter, budget-100 instance with costs $48.6,0.14,2.85,1.5,2.31,1.88$ makes Greedy(50,empty) followed by MES Equal-Split(100) violate half-budget EJR up to one project.
--
--   Differences from the source:
--   - encoding: printed decimals → exact rational numbers; reason: no mathematical value changes.
--   - encoding: named project families → a finite inductive project type; reason: the supporter sets, Greedy output, MES output, and violation are identical.
-- source:
--   arXiv:2606.23320v2, Proposition 8, PDF p. 30

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

inductive Prop8Project
  | large
  | singleton : Fin 10 → Prop8Project
  | shared
  | missed : Fin 3 → Prop8Project
  | block : Fin 20 → Prop8Project
  deriving DecidableEq, Fintype

def prop8Cost : Prop8Project → ℝ
  | .large => 243 / 5
  | .singleton _ => 7 / 50
  | .shared => 57 / 20
  | .missed _ => 3 / 2
  | .block j => if j.val < 19 then 231 / 100 else 47 / 25

def prop8Approvals (i : Fin 100) : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with
    | .large => 89 ≤ i.val
    | .singleton j => i.val = j.val
    | .shared => i.val < 10
    | .missed _ => i.val < 9
    | .block j => if j.val < 19 then
        4 * j.val + 10 ≤ i.val ∧ i.val ≤ 4 * j.val + 13
      else i.val = 9 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88

def prop8GreedyOut : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with | .large | .singleton _ => True | _ => False

def prop8MESOut : Finset Prop8Project :=
  Finset.univ.filter fun p => match p with
    | .large | .singleton _ | .shared | .block _ => True
    | .missed _ => False

/-- Proposition 8, PDFs 30–31, with every printed decimal represented exactly. -/
theorem proposition_8_equal_split_violation_after_greedy :
    ∃ (I : Instance 100 Prop8Project) (π b : Fin 100 → ℝ),
      I.budget = 100 ∧ I.cost = prop8Cost ∧ I.approvals = prop8Approvals ∧
      IsGreedyOutcome I .standard 50 ∅ prop8GreedyOut ∧
      IsEqualSplitPayment I prop8GreedyOut π ∧
      IsPreallocationProfile I prop8GreedyOut (1 / 2) π b ∧
      IsCostMESOutcome I prop8GreedyOut b prop8MESOut ∧
      ¬ EJRk I (1 / 2) 1 prop8MESOut := by sorry

end MixedPB
