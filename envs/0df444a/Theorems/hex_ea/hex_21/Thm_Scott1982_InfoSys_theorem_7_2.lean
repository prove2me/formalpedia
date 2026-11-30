-- Prove2me | Theorems.hex_ea.hex_21.Thm_Scott1982_InfoSys_theorem_7_2
-- name    : Scott1982.InfoSys.theorem_7_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:07.557649+00:00
-- url     : https://prove2.me/theorems/ea210021-01be-5e56-ad4e-ce81426baf86
-- title:
--   Info Sys: theorem 7 2
-- statement:
--   **Theorem 7.2, first sentence (Scott 1982).** Approximable maps `A → B` are
--   exactly the elements of the Definition 7.1 function-space system `|A → B|`.
--   The `apply` / `curry` clauses of the same numbered theorem are proved above
--   and are not this compared declaration.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L1010-L1017
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L1010-L1017

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
open ApproximableMap

theorem Scott1982.InfoSys.theorem_7_2 {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (A : InfoSys α) (B : InfoSys β) :
    (∀ f : ApproximableMap A B,
      element_toApproxMap A B (approxMap_toElement A B f) = f) ∧
    (∀ x : (functionSystem A B).Element,
      approxMap_toElement A B (element_toApproxMap A B x) = x) := by sorry
